# Mathoverflow 503219: Nonvanishing of $2^{-1-it} + 3^{-1-it} + 5^{-1-it}$ (Lean 4)

A self-contained Lean 4 (`v4.34.1`, Mathlib `d13f23b7`) formalization proving `Mathoverflow503219.mathoverflow_503219` from `google-deepmind/formal-conjectures` (`FormalConjectures/Mathoverflow/503219.lean`) verbatim:

$$\forall t \in \mathbb{R}, \quad \frac{1}{2^{1+it}} + \frac{1}{3^{1+it}} + \frac{1}{5^{1+it}} \neq 0$$

from OpenAI's MIT-verified Four Exponentials Conjecture (`OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture` in `openai/math@0a7d702b`, independently verified at [`https://math.mit.edu/~drew/schanuel/`](https://math.mit.edu/~drew/schanuel/)).

## Proof Architecture

1. **`F382/UpstreamExp.lean`**: Pins the exact Mathlib signature `FourExponentialsStatement` matching `OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture`.
2. **`F382/Mathoverflow503219.lean`**: For $t = 0$ the sum is $31/30 \neq 0$. For $t \neq 0$, multiplying by $2^{1+it}$ gives $1 + \frac{2}{3} z + \frac{2}{5} w = 0$ with $z = (3/2)^{-it}$ and $w = (5/2)^{-it}$ on the unit circle. Computing $\operatorname{Re}(z) = -289/300$ and $\operatorname{Re}(w) = -161/180$ shows $z$ and $w$ are quadratic algebraic numbers. Applying the four exponentials conjecture to $x = (1, -it)$ and $y = (\log(3/2), \log(5/2))$ contradicts algebraicity of $\{3/2, 5/2, z, w\}$.
3. **`Audit.lean`**: Verifies exact type alignment with `FormalConjectures/Mathoverflow/503219.lean` and guards `#print axioms` to strictly `[propext, Classical.choice, Quot.sound]`.

## Verification

```bash
chmod +x replay.sh && ./replay.sh
```

- Zero `sorry`, `admit`, `native_decide`, or custom `axiom` declarations.
- `#print axioms Audit.mathoverflow_503219` = `[propext, Classical.choice, Quot.sound]`.

## Scope & Attribution

- Conditional on `FourExponentialsStatement` (proved unconditionally in `openai/math@0a7d702b`, independently checked by Andrew Sutherland at MIT `~drew/schanuel/`).
- License: Apache-2.0 (see `LICENSE` and `NOTICE`).
