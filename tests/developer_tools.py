"""Black-box conformance of the executable's developer tools."""
import json
import pathlib
import subprocess
import tempfile

AX = ".lake/build/bin/ax"

def call(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run([AX, *args], capture_output=True, text=True, timeout=5)

def frame(message: dict) -> bytes:
    body = json.dumps(message, ensure_ascii=False).encode("utf-8")
    return f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body

def decode_frames(data: bytes) -> list[dict]:
    messages = []
    while data:
        header, separator, rest = data.partition(b"\r\n\r\n")
        assert separator, data
        assert header.startswith(b"Content-Length: "), header
        length = int(header.split(b":", 1)[1])
        assert len(rest) >= length
        messages.append(json.loads(rest[:length]))
        data = rest[length:]
    return messages

def request(method: str, request_id: int, params: dict | None = None) -> dict:
    return {"jsonrpc": "2.0", "id": request_id, "method": method, "params": params}

def notification(method: str, params: dict | None = None) -> dict:
    return {"jsonrpc": "2.0", "method": method, "params": params}

def test_cli() -> None:
    version = call("--version")
    assert version.returncode == 0 and version.stdout == "ax 0.1.0-dev\n"
    explanation = call("explain", "unknown-type")
    assert explanation.returncode == 0 and "finite domain" in explanation.stdout
    assert call("explain", "absent").returncode == 2
    with tempfile.TemporaryDirectory() as tmp:
        path = pathlib.Path(tmp) / "example.ax"
        path.write_text("Type T={ A , B }.\n", encoding="utf-8")
        assert call("fmt", str(path)).returncode == 0
        expected = "Type T = {A, B}.\n"
        assert path.read_text() == expected
        assert call("fmt", str(path)).returncode == 0
        assert path.read_text() == expected
        path.write_text("Assert true", encoding="utf-8")
        assert call("fmt", str(path)).returncode == 1
        assert path.read_text() == "Assert true"

def test_lsp() -> None:
    uri = "file:///example.ax"
    messages = [
        request("initialize", 1, {"capabilities": {}}),
        notification("initialized", {}),
        notification("textDocument/didOpen", {"textDocument": {
            "uri": uri, "languageId": "ax", "version": 1,
            "text": "# 😀\nFact missing()."}}),
        notification("textDocument/didChange", {"textDocument": {
            "uri": uri, "version": 2}, "contentChanges": [
            {"text": "Relation r() is closed. Fact r()."}]}),
        notification("textDocument/didClose", {"textDocument": {"uri": uri}}),
        request("shutdown", 2),
        notification("exit"),
    ]
    result = subprocess.run([AX, "lsp"], input=b"".join(map(frame, messages)),
                            capture_output=True, timeout=5)
    assert result.returncode == 0, result.stderr
    assert not result.stderr, result.stderr
    replies = decode_frames(result.stdout)
    assert len(replies) == 5, replies
    assert replies[0]["result"]["capabilities"]["textDocumentSync"]["change"] == 1
    first = replies[1]["params"]
    assert first["uri"] == uri and first["version"] == 1
    assert first["diagnostics"][0]["code"] == "unknown-relation"
    assert first["diagnostics"][0]["range"]["start"] == {"line": 1, "character": 0}
    assert replies[2]["params"]["diagnostics"] == []
    assert replies[3]["params"]["diagnostics"] == []
    assert replies[4]["id"] == 2 and replies[4]["result"] is None

if __name__ == "__main__":
    test_cli()
    test_lsp()
