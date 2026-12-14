# SDLC optimisation

This is a driving application of Ax, not an empirical claim about any particular team.

## Model 1: Dependencies and quality gates

`dependencies.ax` is an Ax programme that answers which activity is ready, which stages depend on build, and whether completed work has satisfied its prerequisites. Run it with:

```sh
ax examples/sdlc/dependencies.ax
```

Expected output:

```text
Assert: satisfied
Find: certain {Build}; possible {Build}
Find: certain {Validate, Release}; possible {Validate, Release}
Assert: satisfied
```

## Model 2: Capacity and work in progress

The executable Lean reference model in [Ax.Models.Delivery](../../Ax/Models/Delivery.lean) specifies the transition semantics that Ax should eventually express directly.

For each discrete time tick, let arrivals be A, queues B, V and R, and capacities cB, cV and cR:

```text
built     = min(B + A, cB)
validated = min(V, cV)
released  = min(R, cR)

B' = B + A - built
V' = V + built - validated
R' = R + validated - released
D' = D + released
```

An item moves at most one stage per tick. No item disappears: the sum of all queues and delivered work increases by exactly the number of arrivals. The Lean implementation proves this invariant for arbitrary nonnegative capacities, arrival rates, states and run lengths.

Illustrative comparison: six arrivals per tick, empty initial queues, twenty ticks.

| Scenario | Build capacity | Validation capacity | Release capacity | Delivered | Build queue | Validation queue | Release queue |
|---|---:|---:|---:|---:|---:|---:|---:|
| Baseline | 3 | 2 | 4 | 36 | 60 | 22 | 2 |
| Faster build | 6 | 2 | 4 | 36 | 0 | 82 | 2 |
| Faster build and validation | 6 | 4 | 4 | 72 | 0 | 44 | 4 |

Doubling build capacity in this model shifts work into the validation queue but does not increase delivery. Doubling validation capacity too increases delivery, although demand still exceeds sustainable capacity. These are exact results of the stated assumptions, not forecasts.

## Language capabilities driven by the application

1. Numeric quantities with units and arithmetic: work items, elapsed time, capacities and costs.
2. Typed transition systems: time steps, queue evolution, conservation, quality gate invariants and eventual delivery under explicit fairness assumptions.
3. Probability: variable service times, failures, rework and uncertainty in completion dates; specify distributions and verify finite inference.
4. Causality: distinguish a capacity change in a model from an identified effect in real data; separate observations, assumptions and interventions.
5. Optimisation: compare admissible interventions under budget, quality and reliability constraints.
6. Evidence and calibration: fit and validate model parameters using timestamped work-item events, CI execution data and production outcomes, with explicit provenance.

A subsequent model must include feedback loops (e.g. failed validation returning work to build), and identify the assumptions needed to compare interventions. The current deterministic model treats items as interchangeable, ignores failures and rework, assumes constant arrivals/capacity and does not estimate individual lead times. It is an oracle for a small future language fragment, not a claim that numeric or temporal Ax syntax already exists.
