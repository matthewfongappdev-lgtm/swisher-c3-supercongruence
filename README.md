# A proof of Swisher's supercongruence (C.3)

Note: [PDF](paper/Fong-Swisher-C3.pdf), [LaTeX source](paper/Fong-Swisher-C3.tex). Lean 4 proof by Matthew Fong (Tonbridge School, Tonbridge, UK), December 2026.

**Source.** H. Swisher, *On the supercongruence conjectures of van Hamme*, Res. Math. Sci. 2 (2015), Art. 18, [arXiv:1504.01028](https://arxiv.org/abs/1504.01028), conjecture (C.3).

Let S(m) = Σ_{k=0}^{m} (4k+1)·C(2k,k)⁴/256ᵏ. For every prime p > 3 and every r ≥ 1, S((pʳ−1)/2) ≡ p·S((pʳ⁻¹−1)/2) modulo p⁴ʳ (`P058.main_theorem`). The best earlier result we know of for all r is modulo p³ʳ (V. J. W. Guo, arXiv:1910.07551). The case r = 1 was already known (L. Long, 2011), and the congruence fails for p = 3.

## What is checked

Every push runs [`.github/workflows/lean.yml`](.github/workflows/lean.yml), which builds `Problems/P058.lean` against a pinned Mathlib, confirms that the files contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`, checks that `P058.main_theorem` uses only `propext`, `Classical.choice` and `Quot.sound`, and re-checks the compiled proofs with `leanchecker`.

## Build it yourself

```bash
git clone https://github.com/matthewfongappdev-lgtm/swisher-c3-supercongruence
cd swisher-c3-supercongruence
lake exe cache get
lake build
bash scripts/check.sh
```

Lean `v4.37.0-rc2`, Mathlib commit `bdc725ffaa1df8a7d6e06c6ea92c75b5b98ffe96`.

## How the result was found

The result was found with an automated pipeline in which large language models (OpenAI GPT and Anthropic Claude models) proposed problems, wrote proofs, reviewed each other's work and produced this Lean formalisation. The author designed the pipeline, selected the problems and made all judgement calls. No result relies on trusting a model: the theorems are machine-checked.
