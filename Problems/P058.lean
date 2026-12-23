import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace P058

set_option maxHeartbeats 1600000

def S (m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (m + 1),
    (4 * (k : ℚ) + 1) * (Nat.choose (2 * k) k : ℚ) ^ 4 / 256 ^ k

/-- Include equality explicitly because Mathlib sets the valuation of zero to zero. -/
def Congruent (p n : ℕ) (x y : ℚ) : Prop :=
  x = y ∨ (n : ℤ) ≤ padicValRat p (x - y)

def D (m : ℕ) : ℚ := 2 * (m : ℚ) + 1

def b (m : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => b m k * (D m - 2*k)^3 * (2*k+1) /
      (16 * ((k : ℚ)+1)^3 * ((m : ℚ)-k))

def a (m k : ℕ) := (D m - 4*k) * b m k
def g (m k : ℕ) := 16 * (D m - k) * (k : ℚ)^3 / D m ^ 3 * b m k

lemma row (m k : ℕ) (hk : k ≤ m) :
    b m k = b (m+1) k * (D (m+1) - 2*k)^3 * ((m : ℚ)+1) /
      (D (m+1)^3 * ((m : ℚ)+1-k)) := by
  induction k with
  | zero =>
    simp only [b, D, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    field_simp
    ring
  | succ k ih =>
    rw [b.eq_2 m k, ih (by omega), b.eq_2 (m+1) k]
    have h : (k : ℚ) < m := by exact_mod_cast Nat.lt_of_succ_le hk
    have h₁ : (m : ℚ) - k ≠ 0 := by linarith
    have h₂ : (m : ℚ) + 1 - k ≠ 0 := by linarith
    simp only [D, Nat.cast_add, Nat.cast_one, show (m : ℚ)+1-(k+1) = m-k by ring]
    field_simp
    <;> ring

lemma telescope (m k : ℕ) (hk : k ≤ m) :
    a (m+1) k - a m k = g (m+1) (k+1) - g (m+1) k := by
  unfold a g
  rw [row m k hk, b.eq_2 (m+1) k]
  have h : (k : ℚ) ≤ m := by exact_mod_cast hk
  have h₂ : (m : ℚ) + 1 - k ≠ 0 := by linarith
  simp only [D, Nat.cast_add, Nat.cast_one]
  field_simp
  <;> ring

lemma diag (m : ℕ) :
    b m m = D m ^ 3 * ((Nat.centralBinom m : ℚ) / 4^m)^4 := by
  induction m with
  | zero => norm_num [b, D, Nat.centralBinom]
  | succ m ih =>
    have hr := row m m le_rfl
    have hs : b (m+1) (m+1) = b m m * D (m+1)^3 * D m /
        (16 * ((m : ℚ)+1)^4) := by
      rw [hr, b.eq_2 (m+1) m]
      simp only [D, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
      field_simp
      <;> ring
    have hc : (↑(m+1) : ℚ) * ↑(Nat.centralBinom (m+1)) =
        2 * (2*(m : ℚ)+1) * ↑(Nat.centralBinom m) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    rw [Nat.cast_add, Nat.cast_one] at hc
    rw [hs, ih, show (Nat.centralBinom (m+1) : ℚ) =
        2 * (2*(m : ℚ)+1) * ↑(Nat.centralBinom m) / (m+1) from
        (eq_div_iff (by positivity)).2 (by rw [mul_comm]; exact hc), pow_succ]
    unfold D
    field_simp
    <;> ring

lemma boundary (m : ℕ) : a m m + g m m =
    (4*(m : ℚ)+1) * (Nat.choose (2*m) m : ℚ)^4 / 256^m := by
  unfold a g
  rw [diag, Nat.centralBinom, div_pow, ← pow_mul, mul_comm m 4, pow_mul,
    show (4:ℚ)^4 = 256 by norm_num]
  unfold D
  field_simp
  <;> ring

lemma exact_sum (m : ℕ) : (∑ k ∈ Finset.range (m+1), a m k) = S m := by
  unfold S
  induction m with
  | zero => norm_num [a, b, D]
  | succ m ih =>
    have ht : (∑ k ∈ Finset.range (m+1), (a (m+1) k - a m k)) =
        g (m+1) (m+1) - g (m+1) 0 := by
      rw [← Finset.sum_range_sub (g (m+1)) (m+1)]
      exact Finset.sum_congr rfl fun k hk => telescope m k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    rw [Finset.sum_sub_distrib, ih, show g (m+1) 0 = 0 by simp [g]] at ht
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := m+1)]
    linarith only [ht, boundary (m+1)]

def A (N : ℚ) (k : ℕ) :=
  ∏ i ∈ Finset.range k, (1 - N / (2 * ((i : ℚ)+1)))

def B (N : ℚ) (k : ℕ) :=
  ∏ i ∈ Finset.range k, ((2*(i : ℚ)+1) / (2*i+1-N))

def term (N : ℚ) (k : ℕ) :=
  (4*((k : ℚ)+1)-N)*N^2 / (8*((k : ℚ)+1)^3) * A N k ^ 3 * B N (k+1)

def T (N : ℚ) (m : ℕ) := ∑ k ∈ Finset.range m, term N k

lemma product_b (m k : ℕ) (h : k < m) :
    b m (k+1) = -(D m)^3 / (8*((k : ℚ)+1)^3) * A (D m) k ^ 3 * B (D m) (k+1) := by
  induction k with
  | zero =>
    have hm : (m : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h
    simp [b, A, B, D]
    field_simp
    <;> ring
  | succ k ih =>
    have hh : (k : ℚ)+1 < m := by exact_mod_cast h
    have hn : (m : ℚ) - (k+1) ≠ 0 := by linarith
    rw [b.eq_2 m (k+1), ih (by omega)]
    have ha : A (D m) (k+1) = A (D m) k * (1-D m/(2*((k : ℚ)+1))) :=
      Finset.prod_range_succ _ _
    have hb : B (D m) (k+1+1) = B (D m) (k+1) *
        ((2*((↑(k+1)):ℚ)+1)/(2*↑(k+1)+1-D m)) :=
      Finset.prod_range_succ _ _
    rw [ha, hb]
    simp only [Nat.cast_add, Nat.cast_one, D,
      show 2*((k : ℚ)+1)+1-(2*m+1) = -2*((m : ℚ)-(k+1)) by ring]
    field_simp
    <;> ring

lemma exact_identity (m : ℕ) : S m = D m * (1 + T (D m) m) := by
  rw [← exact_sum, Finset.sum_range_succ', T, mul_add, Finset.mul_sum, add_comm]
  congr 1
  · simp [a, b]
  · apply Finset.sum_congr rfl
    intro k hk
    unfold a term
    rw [product_b m k (Finset.mem_range.mp hk), Nat.cast_add, Nat.cast_one]
    ring

def R (p r : ℕ) := T ((p : ℚ)^r) ((p^r-1)/2)

lemma exact_power {p : ℕ} (hp : Odd p) (r : ℕ) :
    S ((p^r-1)/2) = (p : ℚ)^r * (1 + R p r) := by
  have h : 2*((p^r-1)/2)+1 = p^r := by
    obtain ⟨k, hk⟩ := hp.pow (n := r)
    omega
  have hd : D ((p^r-1)/2) = (p : ℚ)^r := by
    unfold D
    exact_mod_cast h
  rw [exact_identity, hd, R]

lemma reduction {p r : ℕ} (hp : p.Prime) (h3 : p > 3) (hr : r ≥ 1)
    (ht : Congruent p (3*r) (R p r) (R p (r-1))) :
    Congruent p (4*r) (S ((p^r-1)/2)) ((p : ℚ) * S ((p^(r-1)-1)/2)) := by
  let : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
  rw [exact_power ho, exact_power ho]
  have he : (p : ℚ) * (p : ℚ)^(r-1) = (p : ℚ)^r := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  rw [← mul_assoc, he]
  by_cases hx : R p r = R p (r-1)
  · exact Or.inl (by rw [hx])
  have hv := ht.resolve_left hx
  right
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← mul_sub, add_sub_add_left_eq_sub, padicValRat.mul (pow_ne_zero _ hp0) (sub_ne_zero.mpr hx),
    padicValRat.pow, padicValRat.self hp.one_lt]
  omega

def V (p : ℕ) (e : ℤ) (x : ℚ) := x = 0 ∨ e ≤ padicValRat p x

section
variable {p : ℕ} [Fact p.Prime] {x y : ℚ} {e f : ℤ}

lemma V.weaken (hx : V p e x) (h : f ≤ e) : V p f x :=
  hx.imp id (le_trans h)

lemma V.add (hx : V p e x) (hy : V p e y) : V p e (x+y) := by
  rcases hx with h|h
  · rwa [h, zero_add]
  rcases hy with k|k
  · rw [k, add_zero]
    exact Or.inr h
  by_cases hz : x+y = 0
  · exact Or.inl hz
  exact Or.inr ((le_min h k).trans (padicValRat.min_le_padicValRat_add hz))

lemma V.sub (hx : V p e x) (hy : V p e y) : V p e (x-y) := by
  rw [sub_eq_add_neg]
  apply hx.add
  simpa [V, padicValRat.neg] using hy

lemma V.mul (hx : V p e x) (hy : V p f y) : V p (e+f) (x*y) := by
  by_cases h : x = 0
  · exact Or.inl (by rw [h, zero_mul])
  by_cases k : y = 0
  · exact Or.inl (by rw [k, mul_zero])
  exact Or.inr (by rw [padicValRat.mul h k]; exact add_le_add (hx.resolve_left h) (hy.resolve_left k))

lemma V.sum {ι : Type} (s : Finset ι) (u : ι → ℚ) (h : ∀ i ∈ s, V p e (u i)) :
    V p e (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma abel (w P Q : ℕ → ℚ) (m : ℕ)
    (hi : ∀ i ≤ m, V p 0 (P i) ∧ V p 0 (Q i))
    (hp : ∀ i < m, V p e ((∑ j ∈ Finset.range (i+1), w j) * (P (i+1) - P i)))
    (hq : ∀ i < m, V p e ((∑ j ∈ Finset.range i, w j) * (Q (i+1) - Q i))) :
    V p e ((∑ i ∈ Finset.range m, w i * P i * Q (i+1)) -
      (∑ i ∈ Finset.range m, w i) * P m * Q m) := by
  induction m with
  | zero => exact Or.inl (by simp)
  | succ m ih =>
    have a₁ := ih (fun i h => hi i (by omega)) (fun i h => hp i (by omega))
      (fun i h => hq i (by omega))
    have a₂ := (hp m (by omega)).mul (hi (m+1) le_rfl).2
    have a₃ := (hq m (by omega)).mul (hi m (by omega)).1
    rw [add_zero] at a₂ a₃
    rw [Finset.sum_range_succ] at a₂
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := m)]
    convert (a₁.sub a₂).sub a₃ using 1
    ring

end

section
variable {p : ℕ} [Fact p.Prime] {r : ℤ}

lemma quadratic {ι : Type} (s : Finset ι) (x : ι → ℚ) (h : ∀ i ∈ s, V p r (x i)) :
    V p (2*r) ((∑ i ∈ s, x i)^2 - ∑ i ∈ s, (x i)^2) := by
  have hs := V.sum s x h
  have hh := hs.mul hs
  rw [← pow_two, ← two_mul] at hh
  apply hh.sub
  apply V.sum
  intro i hi
  rw [pow_two, two_mul]
  exact (h i hi).mul (h i hi)

lemma productTaylor {ι : Type} (s : Finset ι) (x : ι → ℚ) (hr : 0 ≤ r)
    (h : ∀ i ∈ s, V p r (x i)) :
    V p (3*r) (2*((∏ i ∈ s, (1+x i))-1-(∑ i ∈ s, x i)) -
      ((∑ i ∈ s, x i)^2 - ∑ i ∈ s, (x i)^2)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, V p r (x j) := fun j hj => h j (by simp [hj])
    have hx := h i (by simp)
    have hu : V p 0 (1 + x i) :=
      V.add (Or.inr (by simp)) (hx.weaken hr)
    have h₁ := hu.mul (ih hs)
    have h₂ := hx.mul (quadratic s x hs)
    rw [zero_add] at h₁
    rw [show r+2*r = 3*r by ring] at h₂
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    convert h₁.add h₂ using 1
    ring

lemma productBound {ι : Type} (s : Finset ι) (x : ι → ℚ) {d : ℤ}
    (hd : 0 ≤ d) (hr : d ≤ r) (hp : p > 3)
    (h : ∀ i ∈ s, V p r (x i))
    (h₁ : V p (r+2*d) (∑ i ∈ s, x i))
    (h₂ : V p (2*r+d) (∑ i ∈ s, (x i)^2)) :
    V p (r+2*d) ((∏ i ∈ s, (1+x i))-1) := by
  have hs := h₁.mul h₁
  rw [← pow_two] at hs
  have ht := (productTaylor s x (hd.trans hr) h).weaken (f := r+2*d) (by omega)
  have hv := ht.add ((hs.weaken (by omega)).sub (h₂.weaken (by omega)))
  rw [sub_add_cancel, mul_sub] at hv
  have hw := hv.add (h₁.add h₁)
  rw [← two_mul, sub_add_cancel] at hw
  rcases hw with hw|hw
  · exact Or.inl ((mul_eq_zero.mp hw).resolve_left (by norm_num))
  by_cases hz : (∏ i ∈ s, (1+x i))-1 = 0
  · exact Or.inl hz
  have hu : padicValRat p 2 = 0 := by
    have hn : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using (show padicValRat p (↑(2:ℕ)) = 0 by
      rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hn, Nat.cast_zero])
  rw [padicValRat.mul (by norm_num) hz, hu, zero_add] at hw
  exact Or.inr hw

end

section
variable {p : ℕ} [Fact p.Prime] {x : ℚ} {e : ℤ}

lemma V.one_sub_unit (he : 0 < e) (h : V p e x) :
    1-x ≠ 0 ∧ padicValRat p (1-x) = 0 := by
  rcases h with hx|hx
  · simp [hx]
  have hn : x ≠ 0 := by
    intro hz
    rw [hz] at hx
    simp at hx
    omega
  have hh : 1 + -x ≠ 0 := by
    rw [← sub_eq_add_neg, sub_ne_zero]
    intro heq
    rw [← heq] at hx
    simp at hx
    omega
  rw [sub_eq_add_neg]
  refine ⟨hh, by
    rw [padicValRat.add_eq_of_lt hh one_ne_zero (neg_ne_zero.mpr hn) (by
      rw [padicValRat.neg]; simpa using he.trans_le hx)]
    simp⟩

lemma V.inverse_error (he : 0 < e) (h : V p e (x-1)) :
    V p e (x⁻¹-1) := by
  have hh : V p e (1-x) := by
    rw [← neg_sub x 1]
    simpa only [V, neg_eq_zero, padicValRat.neg] using h
  have hu := V.one_sub_unit he hh
  rw [sub_sub_cancel] at hu
  have hi : V p 0 x⁻¹ := Or.inr (by rw [padicValRat.inv, hu.2]; simp)
  have ht := hi.mul hh
  rw [zero_add, mul_sub, mul_one, inv_mul_cancel₀ hu.1] at ht
  exact ht

lemma V.prod {ι : Type} (s : Finset ι) (x : ι → ℚ) (h : ∀ i ∈ s, V p 0 (x i)) :
    V p 0 (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inr (by simp)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simpa using (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

lemma scaledProduct {ι : Type} (s : Finset ι) (u : ι → ℚ) {r d : ℤ}
    (hd : 0 ≤ d) (hr : d ≤ r) (hp : p > 3) (hx : V p r x)
    (h : ∀ i ∈ s, V p 0 (u i))
    (h₁ : V p (2*d) (∑ i ∈ s, u i))
    (h₂ : V p d (∑ i ∈ s, u i ^ 2)) :
    V p (r+2*d) ((∏ i ∈ s, (1+x*u i))-1) := by
  apply productBound s (fun i => x*u i) hd hr hp
  · intro i hi
    simpa using hx.mul (h i hi)
  · rw [← Finset.mul_sum]
    exact hx.mul h₁
  · simp only [mul_pow, ← Finset.mul_sum]
    rw [pow_two x, two_mul]
    exact (hx.mul hx).mul h₂

end

section
variable {p r : ℕ} [hp : Fact p.Prime]

lemma smallRatio (j : ℕ) (hj : 0 < j) (hlt : j < p^r) :
    V p 1 ((p : ℚ)^r / j) := by
  have h : multiplicity p j < r := by
    by_contra! h
    exact (Nat.not_le.mpr hlt) (Nat.le_of_dvd hj
      ((pow_dvd_pow p h).trans (pow_multiplicity_dvd p j)))
  have h₀ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  right
  rw [padicValRat.div (pow_ne_zero _ h₀) (by positivity), padicValRat.pow,
    padicValRat.self hp.out.one_lt, padicValRat.of_nat]
  omega

lemma evenRatio (i : ℕ) (hi : 2*(i+1) < p^r) :
    V p 1 ((p : ℚ)^r / (2*((i : ℚ)+1))) := by
  simpa using smallRatio (p := p) (r := r) (2*(i+1)) (by omega) hi

lemma oddRatio (i : ℕ) (hi : 2*i+1 < p^r) :
    V p 1 ((p : ℚ)^r / (2*(i : ℚ)+1)) := by
  simpa using smallRatio (p := p) (r := r) (2*i+1) (by omega) hi

lemma Bfactor (N : ℚ) (i : ℕ) :
    (2*(i : ℚ)+1)/(2*i+1-N) = (1-N/(2*i+1))⁻¹ := by
  rw [one_sub_div (by positivity), inv_div]

lemma integralAB (k : ℕ) (hk : 2*k < p^r) :
    V p 0 (A ((p : ℚ)^r) k) ∧ V p 0 (B ((p : ℚ)^r) k) := by
  constructor
  · apply V.prod
    intro i hi
    have h := Finset.mem_range.mp hi
    exact Or.inr (le_of_eq (V.one_sub_unit (by decide : (0:ℤ) < 1)
      (evenRatio (p := p) (r := r) i (by omega))).2.symm)
  · apply V.prod
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [Bfactor]
    right
    rw [padicValRat.inv, (V.one_sub_unit (by decide : (0:ℤ) < 1)
      (oddRatio (p := p) (r := r) i (by omega))).2]
    simp

end

section
variable {p r : ℕ} [hp : Fact p.Prime]

lemma V.cube {x : ℚ} (h : V p 0 x) : V p 0 (x^3) := by
  rw [pow_succ, pow_two]
  exact (h.mul h).mul h

lemma weightedBound (m : ℕ) (hm : 2*m < p^r) (w : ℕ → ℚ)
    (hw : V p r (∑ i ∈ Finset.range m, w i))
    (he : ∀ i < m, V p 0 ((∑ j ∈ Finset.range (i+1), w j) / (2*((i : ℚ)+1))))
    (ho : ∀ i < m, V p 0 ((∑ j ∈ Finset.range i, w j) / (2*(i : ℚ)+1))) :
    V p r (∑ i ∈ Finset.range m, w i * A ((p : ℚ)^r) i ^ 3 * B ((p : ℚ)^r) (i+1)) := by
  let N := (p : ℚ)^r
  have hN : V p r N := Or.inr (by
    unfold N
    rw [padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one])
  have hi : ∀ i ≤ m, V p 0 (A N i) ∧ V p 0 (B N i) :=
    fun i h => integralAB i (by omega)
  have ha : ∀ i < m, V p r ((∑ j ∈ Finset.range (i+1), w j) *
      (A N (i+1)^3 - A N i^3)) := by
    intro i h
    let z := 1-N/(2*((i : ℚ)+1))
    have hz : V p 0 z := Or.inr (le_of_eq (V.one_sub_unit (by decide : (0:ℤ) < 1)
      (evenRatio (p := p) (r := r) i (by omega))).2.symm)
    have hc : V p 0 (z*z+z+1) := ((hz.mul hz).add hz).add (Or.inr (by simp))
    have ht := (((he i h).mul hN).mul (hi i h.le).1.cube).mul hc
    simp only [zero_add, add_zero] at ht
    have hs : A N (i+1) = A N i * z := Finset.prod_range_succ _ _
    rw [hs]
    have hzero : V p (↑r) 0 := Or.inl rfl
    convert hzero.sub ht using 1
    unfold z
    ring
  have hb : ∀ i < m, V p r ((∑ j ∈ Finset.range i, w j) *
      (B N (i+1) - B N i)) := by
    intro i h
    have ht := ((ho i h).mul hN).mul (hi (i+1) h).2
    simp only [zero_add, add_zero] at ht
    have hs : B N (i+1) = B N i * ((2*(i : ℚ)+1)/(2*i+1-N)) :=
      Finset.prod_range_succ _ _
    have hn : 1-N/(2*(i : ℚ)+1) ≠ 0 :=
      (V.one_sub_unit (by decide : (0:ℤ) < 1)
        (oddRatio (p := p) (r := r) i (by omega))).1
    rw [Bfactor] at hs
    have hb0 : B N (i+1) * (1-N/(2*(i : ℚ)+1)) = B N i := by
      rw [hs, mul_assoc, inv_mul_cancel₀ hn, mul_one]
    convert ht using 1
    rw [← hb0]
    ring
  have ht := abel w (fun i => A N i ^ 3) (B N) m
    (fun i h => ⟨(hi i h).1.cube, (hi i h).2⟩) ha hb
  have hu := (hw.mul (hi m le_rfl).1.cube).mul (hi m le_rfl).2
  simp only [add_zero] at hu
  simpa only [sub_add_cancel] using ht.add hu

end


section
variable {p : ℕ} [hp : Fact p.Prime] {e : ℤ}

def U (p i : ℕ) : ℚ := if p ∣ i then 0 else (i : ℚ)⁻¹
def H (p n : ℕ) := ∑ i ∈ Finset.range n, U p (i+1)^2

lemma uint (i : ℕ) : V p 0 (U p i) := by
  unfold U
  split
  · exact Or.inl rfl
  next hi =>
    right
    rw [padicValRat.inv, padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hi]
    simp

lemma reflectU {i j n : ℕ} (h : i+j=n) (hn : p ∣ n) :
    U p i + U p j = (n : ℚ)*U p i*U p j := by
  subst n
  have hd : p ∣ i ↔ p ∣ j := by
    constructor
    · intro hi
      exact (Nat.dvd_add_right hi).mp hn
    · intro hj
      exact (Nat.dvd_add_left hj).mp hn
  by_cases hi : p ∣ i
  · simp [U, hi, hd.mp hi]
  have hj := mt hd.mpr hi
  have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast show i ≠ 0 from fun h => hi (h ▸ dvd_zero p)
  have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast show j ≠ 0 from fun h => hj (h ▸ dvd_zero p)
  simp only [U, ite_eq_right hi, ite_eq_right hj, Nat.cast_add]
  field_simp
  ring

lemma reflectSq {i j n : ℕ} (h : i+j=n) (hn : p ∣ n) (hv : V p e n) :
    V p e (U p i^2 - U p j^2) := by
  rw [sq_sub_sq, reflectU h hn]
  simpa using ((hv.mul (uint i)).mul (uint j)).mul ((uint i).sub (uint j))

lemma folded (f : ℕ → ℚ) (s : ℕ) :
    (∑ i ∈ Finset.range (2*s), f i) =
    ∑ i ∈ Finset.range s, (f (2*i) + f (2*i+1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]


lemma Hpair (s t : ℕ) (hn : p ∣ s+t+1) (hv : V p e (↑(s+t+1 : ℕ))) :
    V p e (H p (s+t+1) - H p s - H p t) := by
  unfold H
  rw [Finset.sum_range_succ, show U p (s+t+1) = 0 by simp [U, hn],
    zero_pow (by decide : 2 ≠ 0), add_zero, Finset.sum_range_add, add_sub_cancel_left,
    ← Finset.sum_range_reflect (fun i => U p (s+i+1)^2) t, ← Finset.sum_sub_distrib]
  apply V.sum
  intro i hi
  simp only [Finset.mem_range] at hi
  exact reflectSq (by omega) hn hv

lemma twoU (h3 : p > 3) (i : ℕ) : 2 * U p (2*i) = U p i := by
  have ht : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [U, hp.out.dvd_mul, ht, false_or, Nat.cast_mul, Nat.cast_ofNat]
  split
  · ring
  rw [mul_inv_rev]
  ring

lemma halfOdd (h3 : p > 3) (s : ℕ) (hn : p ∣ 2*s+1)
    (hv : V p e (↑(2*s+1 : ℕ))) : V p e (H p s) := by
  have ha := Hpair (p := p) (e := e) s s (by rwa [← two_mul]) (by rwa [← two_mul])
  rw [← two_mul] at ha
  have hb : V p e (H p (2*s+1) - 2 * ∑ i ∈ Finset.range s, U p (2*(i+1))^2) := by
    unfold H
    rw [Finset.sum_range_succ, show U p (2*s+1) = 0 by simp [U, hn],
      zero_pow (by decide : 2 ≠ 0), add_zero, folded, Finset.sum_add_distrib]
    simp only [show ∀ i : ℕ, 2*i+1+1 = 2*(i+1) by intro i; omega]
    rw [two_mul, add_sub_add_right_eq_sub, ← Finset.sum_range_reflect
      (fun i => U p (2*i+1)^2) s, ← Finset.sum_sub_distrib]
    apply V.sum
    intro i hi
    simp only [Finset.mem_range] at hi
    exact reflectSq (by omega) hn hv
  have hc : H p s = 4 * ∑ i ∈ Finset.range s, U p (2*(i+1))^2 := by
    unfold H
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← twoU h3 (i+1)]
    ring
  have hq : V p 0 ((3:ℚ)⁻¹) := by
    simpa [U, show ¬ p ∣ 3 from Nat.not_dvd_of_pos_of_lt (by decide) h3] using
      (uint (p := p) 3)
  have hd := ((hb.sub ha).add (hb.sub ha)).mul hq
  rw [add_zero, hc] at hd
  rw [hc]
  convert hd using 1
  ring

lemma halfUnit (h3 : p > 3) : V p 0 ((2:ℚ)⁻¹) := by
  simpa [U, show ¬ p ∣ 2 from Nat.not_dvd_of_pos_of_lt (by decide) (by omega)] using
    (uint (p := p) 2)

lemma Hfull (h3 : p > 3) (n : ℕ) (hn : p ∣ n) (hv : V p e n) :
    V p e (H p n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · exact Or.inl (by simp [hz, H])
    let s := n/2
    have hs : s = n/2 := rfl
    rcases show n = 2*s+1 ∨ n = 2*s by omega with h|h
    · rw [h] at hn hv ⊢
      have ht := halfOdd h3 s hn hv
      rw [two_mul] at hn hv ⊢
      simpa using ((Hpair s s hn hv).add ht).add ht
    · have ht : p ∣ s := (hp.out.dvd_mul.mp (h ▸ hn : p ∣ 2*s)).resolve_left
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
      have hu := hv.mul (halfUnit h3)
      rw [add_zero, h, Nat.cast_mul, Nat.cast_ofNat,
        show (2:ℚ)*s*2⁻¹ = s by ring] at hu
      have hw := ih s (by omega) ht hu
      have he : n = s+(s-1)+1 := by omega
      have hk : H p s = H p (s-1) := by
        have hh : H p (s-1+1) = H p (s-1) := by
          unfold H
          rw [Finset.sum_range_succ, show s-1+1=s by omega]
          simp [U, ht]
        rwa [show s-1+1=s by omega] at hh
      rw [he] at hn hv ⊢
      have hh := Hpair s (s-1) hn hv
      rw [← hk] at hh
      simpa using (hh.add hw).add hw

lemma Hfirst (h3 : p > 3) (m : ℕ) (hn : p ∣ m+1) (hv : V p e (↑(m+1 : ℕ))) :
    V p (2*e) (∑ i ∈ Finset.range (m+1), U p (i+1)) := by
  let N := (↑(m+1 : ℕ) : ℚ)
  have hs := hv.mul (Hfull h3 (m+1) hn hv)
  unfold H at hs
  rw [Finset.sum_range_succ, show U p (m+1) = 0 by simp [U, hn],
    zero_pow (by decide : 2 ≠ 0), add_zero] at hs
  have hh : V p (e+e) (∑ i ∈ Finset.range m,
      (U p (i+1) + U p (m-1-i+1) + N * U p (i+1)^2)) := by
    apply V.sum
    intro i hi
    simp only [Finset.mem_range] at hi
    have hr := reflectU (i := i+1) (j := m-1-i+1) (by omega) hn
    have ht := ((((hv.mul hv).mul (uint (i+1))).mul (uint (i+1))).mul (uint (m-1-i+1)))
    simp only [add_zero] at ht
    rw [hr]
    have ha := congrArg (fun x : ℚ => N * U p (i+1) * x) hr
    unfold N at *
    convert ht using 1
    linarith only [ha]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_reflect (fun i => U p (i+1)) m] at hh
  have ht := (hh.sub hs).mul (halfUnit h3)
  rw [add_zero] at ht
  rw [Finset.sum_range_succ, show U p (m+1) = 0 by simp [U, hn], add_zero, two_mul]
  unfold N at ht
  convert ht using 1
  ring

lemma Hzero (n : ℕ) : V p 0 (H p n) := by
  apply V.sum
  intro i _
  rw [pow_two]
  simpa using (uint (p := p) (i+1)).mul (uint (i+1))

lemma Hdiv (h3 : p > 3) (s n : ℕ) (h : n=s ∨ n=2*s+1) :
    V p 0 (H p s / n) := by
  by_cases hn : p ∣ n
  · by_cases hz : H p s = 0
    · exact Or.inl (by simp [hz])
    by_cases hn0 : (n : ℚ) = 0
    · exact Or.inl (by simp [hn0])
    have hv : V p (padicValRat p n) (H p s) := by
      rcases h with rfl|rfl
      · exact Hfull h3 _ hn (Or.inr le_rfl)
      · exact halfOdd h3 s hn (Or.inr le_rfl)
    right
    rw [padicValRat.div hz hn0]
    exact sub_nonneg.mpr (hv.resolve_left hz)
  simpa [U, hn, div_eq_mul_inv] using (Hzero (p := p) s).mul (uint n)

lemma weightedUnits (h3 : p > 3) (r m : ℕ) (hr : 1 ≤ r) (hm : 2*m+1=p^r) :
    V p r (∑ i ∈ Finset.range m, U p (i+1)^2 *
      A ((p : ℚ)^r) i ^ 3 * B ((p : ℚ)^r) (i+1)) := by
  apply weightedBound m (by omega) (fun i => U p (i+1)^2)
  · apply halfOdd h3
    · rw [hm]
      exact dvd_pow_self _ (by omega)
    rw [hm, Nat.cast_pow]
    right
    rw [padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one]
  · intro i _
    have ht := (Hdiv h3 (i+1) (i+1) (Or.inl rfl)).mul (halfUnit h3)
    rw [add_zero, Nat.cast_add, Nat.cast_one] at ht
    change V p 0 (H p (i+1) / _)
    convert ht using 1
    rw [div_mul_eq_div_div_swap, div_eq_mul_inv _ (2:ℚ)]
  · intro i _
    simpa [H] using Hdiv h3 i (2*i+1) (Or.inr rfl)

lemma unitTerms (h3 : p > 3) (r m : ℕ) (hr : 1 ≤ r) (hm : 2*m+1=p^r) :
    V p (3*(r:ℤ)) (∑ i ∈ Finset.range m,
      if p ∣ i+1 then 0 else term ((p : ℚ)^r) i) := by
  let N := (p : ℚ)^r
  have hv : V p r N := Or.inr (by
    unfold N
    rw [padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one])
  have ht := (((hv.mul hv).mul (halfUnit h3)).mul (weightedUnits h3 r m hr hm))
  rw [add_zero, show (r:ℤ)+r+r=3*r by ring, Finset.mul_sum] at ht
  suffices hh : V p (3*(r:ℤ)) (∑ i ∈ Finset.range m,
      N*N*2⁻¹*(U p (i+1)^2*A N i^3*B N (i+1)) -
      (∑ i ∈ Finset.range m, if p ∣ i+1 then 0 else term N i)) by
    simpa only [N, sub_sub_cancel] using ht.sub hh
  rw [← Finset.sum_sub_distrib]
  apply V.sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  by_cases h : p ∣ i+1
  · exact Or.inl (by simp [h, U])
  have ha := (integralAB (p := p) (r := r) i (by omega)).1
  have hb := (integralAB (p := p) (r := r) (i+1) (by omega)).2
  have hu := (halfUnit h3).mul (uint (i+1))
  rw [add_zero] at hu
  have hw := ((((hv.mul hv).mul hv).mul hu.cube).mul ha.cube).mul hb
  simp only [add_zero, show (r:ℤ)+r+r=3*r by ring] at hw
  simp only [ite_eq_right h, term, U, Nat.cast_add, Nat.cast_one] at *
  unfold N at *
  convert hw using 1
  field_simp
  <;> ring

def F (x : ℚ) (n : ℕ) := ∏ i ∈ Finset.range n, (1-x/((i:ℚ)+1))
def E (p : ℕ) (x : ℚ) (n : ℕ) := ∏ i ∈ Finset.range n, (1+ -x*U p (i+1))

lemma Fsplit (x : ℚ) (n m : ℕ) (h : ∀ j : ℕ, p*(j+1) ≤ n ↔ j < m) :
    F (p*x) n = F x m * E p (p*x) n := by
  let f := fun i : ℕ => if p ∣ i+1 then 1-(p:ℚ)*x/((i:ℚ)+1) else 1
  have hf : (∏ i ∈ Finset.range n, f i) = F x m := by
    unfold f F
    rw [← Finset.prod_filter]
    symm
    apply Finset.prod_bij (fun j _ => p*(j+1)-1)
    · intro j hj
      have hu := (h j).mpr (Finset.mem_range.mp hj)
      have ht := Nat.mul_pos hp.out.pos (Nat.succ_pos j)
      rw [Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel ht]
      exact ⟨lt_of_lt_of_le (Nat.sub_lt ht (by decide)) hu, dvd_mul_right _ _⟩
    · intro i _ j _ hij
      have hi := Nat.mul_pos hp.out.pos (Nat.succ_pos i)
      have hj := Nat.mul_pos hp.out.pos (Nat.succ_pos j)
      have he := congrArg (fun x : ℕ => x+1) hij
      change p*(i+1)-1+1 = p*(j+1)-1+1 at he
      rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, Nat.mul_right_inj hp.out.ne_zero] at he
      omega
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨hi, j, hj⟩ := hi
      cases j with
      | zero => simp at hj
      | succ j => exact ⟨j, Finset.mem_range.mpr (h j |>.mp (by omega)), by omega⟩
    · intro j _
      have ht := Nat.mul_pos hp.out.pos (Nat.succ_pos j)
      have he : (↑(p*(j+1)-1 : ℕ) : ℚ)+1 = p*((j:ℚ)+1) := by
        exact_mod_cast Nat.sub_add_cancel ht
      have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      rw [he, mul_div_mul_left _ _ hp0]
  rw [← hf, F, E, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : p ∣ i+1 <;> simp [f, U, hi, div_eq_mul_inv, sub_eq_add_neg]

lemma Ebound {x : ℚ} {r : ℤ} (h3 : p > 3) (n : ℕ) (hn : p ∣ n)
    (hv : V p e n) (he : 0 ≤ e) (hr : e ≤ r) (hx : V p r x) :
    V p (r+2*e) (E p x n - 1) := by
  cases n with
  | zero => exact Or.inl (by simp [E])
  | succ m =>
    have hh : V p r (-x) := by simpa [V, padicValRat.neg] using hx
    exact scaledProduct _ (fun i => U p (i+1)) he hr h3 hh (fun i _ => uint _)
      (Hfirst h3 m hn hv) (Hfull h3 _ hn hv)

lemma V.combine {x y : ℚ} (he : 0 ≤ e) (hx : V p e (x-1)) (hy : V p e (y-1)) :
    V p e (x*y-1) := by
  have hu : V p 0 x := by simpa using (hx.weaken he).add (show V p 0 1 from Or.inr (by simp))
  have ht := hu.mul hy
  rw [zero_add] at ht
  convert ht.add hx using 1
  ring

lemma Aeq (x : ℚ) (n : ℕ) : A x n = F (x/2) n := by
  unfold A F
  apply Finset.prod_congr rfl
  intro i _
  field_simp 

lemma FB (N : ℚ) (n : ℕ) (hn : 2*(n:ℚ) < N) :
    F N (2*n) * B N n = A N n := by
  induction n with
  | zero => simp [A,B,F]
  | succ n ih =>
    push_cast at hn
    specialize ih (by linarith)
    have ht : 2*(n:ℚ)+1-N ≠ 0 := by linarith
    unfold F B A at *
    rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
    push_cast
    rw [show 2*(n:ℚ)+1+1=2*(n+1) by ring]
    field_simp

lemma Fne (N : ℚ) (n : ℕ) (hn : (n:ℚ) < N) : F N n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have hh : (i:ℚ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
  rw [one_sub_div (by positivity)]
  exact div_ne_zero (by linarith) (by positivity)

lemma ABsplit (M : ℚ) (j k : ℕ) (hk : k+1=p*(j+1))
    (hm : 2*((j:ℚ)+1) < M) :
    A (p*M) k = A M j * E p (p*M/2) (k+1) ∧
    B (p*M) (k+1) = B M (j+1) * (E p (p*M/2) (k+1) * (E p (p*M) (2*(k+1)))⁻¹) := by
  have hp0 := hp.out.pos
  have hn : 2*(↑(k+1 : ℕ):ℚ) < p*M := by
    rw [hk, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_left_comm]
    exact mul_lt_mul_of_pos_left hm (by positivity)
  have hs : ∀ i : ℕ, p*(i+1) ≤ k+1 ↔ i < j+1 := by
    intro i
    rw [hk, Nat.mul_le_mul_left_iff hp0]
    omega
  have ht : ∀ i : ℕ, p*(i+1) ≤ k ↔ i < j := by
    intro i
    rw [← Nat.lt_succ_iff, Nat.succ_eq_add_one, hk, Nat.mul_lt_mul_left hp0]
    omega
  have hu : ∀ i : ℕ, p*(i+1) ≤ 2*(k+1) ↔ i < 2*(j+1) := by
    intro i
    rw [hk, mul_left_comm 2 p, Nat.mul_le_mul_left_iff hp0]
    omega
  constructor
  · rw [Aeq, Aeq, mul_div_assoc, Fsplit _ _ _ ht]
    have hd : p ∣ k+1 := hk ▸ dvd_mul_right _ _
    simp [E, Finset.prod_range_succ, U, hd]
  have ha := FB (p*M) (k+1) hn
  rw [Aeq, mul_div_assoc, Fsplit _ _ _ hs, ← Aeq, Fsplit _ _ _ hu,
    ← FB M (j+1) (by simpa using hm)] at ha
  have hne := Fne (p*M) (2*(k+1)) (by simpa using hn)
  rw [Fsplit _ _ _ hu] at hne
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hne
  rw [mul_div_assoc]
  apply mul_left_cancel₀ (mul_ne_zero h₁ h₂)
  rw [ha]
  field_simp

def coeff (N t : ℚ) := (4*t-N)*N^2/(8*t^3)

lemma coeffV (h3 : p > 3) {d : ℤ} (hd : 0 ≤ d) (N t : ℚ) (ht : t ≠ 0)
    (hv : V p d (N/t)) : V p (2*d) (coeff N t) := by
  have h1 : V p 0 1 := Or.inr (by simp)
  have h4 : V p 0 4 := by exact (by
    convert (h1.add h1).add (h1.add h1) using 1
    norm_num)
  have hu := ((h4.sub (hv.weaken hd)).mul (hv.mul hv)).mul (halfUnit h3).cube
  rw [zero_add, add_zero, ← two_mul] at hu
  convert hu using 1
  unfold coeff
  field_simp
  ring

lemma multipleTerm (h3 : p > 3) (r j k : ℕ) (hk : k+1=p*(j+1))
    (hj : 2*(j+1) < p^r) :
    V p (3*((r:ℤ)+1)) (term ((p:ℚ)^(r+1)) k - term ((p:ℚ)^r) j) := by
  let a := padicValRat p (↑(k+1 : ℕ))
  let M := (p:ℚ)^r
  let N := (p:ℚ)*M
  have ha : 0 ≤ a := by unfold a; rw [padicValRat.of_nat]; omega
  have hb : a ≤ (r:ℤ)+1 := by
    have ht := Nat.mul_lt_mul_of_pos_left (show j+1 < p^r by omega) hp.out.pos
    rw [← hk, ← pow_succ'] at ht
    have hh := smallRatio (p := p) (r := r+1) (k+1) (by omega) ht
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hu := hh.resolve_left (div_ne_zero (pow_ne_zero _ hp0) (by positivity))
    rw [padicValRat.div (pow_ne_zero _ hp0) (by positivity), padicValRat.pow,
      padicValRat.self hp.out.one_lt, mul_one] at hu
    unfold a
    omega
  have hn : V p ((r:ℤ)+1) N := by
    unfold N M
    rw [← pow_succ']
    right
    rw [padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one]
    omega
  have hd : p ∣ k+1 := hk ▸ dvd_mul_right _ _
  have hv : V p a (↑(k+1 : ℕ)) := Or.inr le_rfl
  have hx := hn.mul (halfUnit h3)
  rw [add_zero, ← div_eq_mul_inv] at hx
  have hA := Ebound h3 _ hd hv ha hb hx
  have h2 : V p a (↑(2*(k+1) : ℕ)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, two_mul]
    exact hv.add hv
  have hB := V.inverse_error (by omega : 0 < (r:ℤ)+1+2*a)
    (Ebound h3 _ (dvd_mul_of_dvd_right hd 2) h2 ha hb hn)
  have he : 0 ≤ (r:ℤ)+1+2*a := by omega
  have hw := V.combine he (V.combine he (V.combine he hA hA) hA) (V.combine he hA hB)
  have ht : V p ((r:ℤ)+1-a) (N / ↑(k+1 : ℕ)) := by
    by_cases hz : N = 0
    · exact Or.inl (by simp [hz])
    right
    rw [padicValRat.div hz (by positivity)]
    exact sub_le_sub (hn.resolve_left hz) le_rfl
  have hc := coeffV h3 (sub_nonneg.mpr hb) N _ (by positivity) ht
  have hi := (integralAB (p := p) (r := r) j (by omega)).1
  have ho := (integralAB (p := p) (r := r) (j+1) hj).2
  have hz := (((hc.mul hi.cube).mul ho).mul hw)
  rw [add_zero, add_zero, show 2*((r:ℤ)+1-a)+(r+1+2*a)=3*(r+1) by ring] at hz
  have hm : 2*((j:ℚ)+1) < M := by unfold M; exact_mod_cast hj
  obtain ⟨ha',hb'⟩ := ABsplit M j k hk hm
  have heq : coeff N (↑(k+1 : ℕ)) = coeff M (j+1) := by
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    unfold coeff N
    rw [hk, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [pow_succ']
  change V p _ (coeff N ((k:ℚ)+1) * A N k ^ 3 * B N (k+1) -
    coeff M (j+1) * A M j ^ 3 * B M (j+1))
  rw [← heq, Nat.cast_add, Nat.cast_one, ha', hb']
  rw [Nat.cast_add, Nat.cast_one] at hz
  convert hz using 1
  unfold N M
  ring

lemma recurrence (h3 : p > 3) (r : ℕ) :
    V p (3*((r:ℤ)+1)) (R p (r+1) - R p r) := by
  let n := (p^(r+1)-1)/2
  let m := (p^r-1)/2
  let f := term ((p:ℚ)^(r+1))
  let g := term ((p:ℚ)^r)
  let b := fun j : ℕ => p*(j+1)-1
  have hn : 2*n+1=p^(r+1) := by
    obtain ⟨k,hk⟩ := (hp.out.odd_of_ne_two (by omega)).pow (n := r+1)
    unfold n
    omega
  have hm : 2*m+1=p^r := by
    obtain ⟨k,hk⟩ := (hp.out.odd_of_ne_two (by omega)).pow (n := r)
    unfold m
    omega
  have hb : ∀ j, b j+1=p*(j+1) := fun j =>
    Nat.sub_add_cancel (Nat.mul_pos hp.out.pos (Nat.succ_pos j))
  have hs : ∀ j : ℕ, p*(j+1) ≤ n ↔ j < m := by
    intro j
    have ht : 2*(p*(j+1)) < p^(r+1) ↔ 2*(j+1)<p^r := by
      rw [pow_succ', mul_left_comm 2 p, Nat.mul_lt_mul_left hp.out.pos]
    omega
  have he : (∑ i ∈ Finset.range n, if p ∣ i+1 then f i else 0) =
      ∑ j ∈ Finset.range m, f (b j) := by
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun j _ => b j)
    · intro j hj
      have ht := (hs j).mpr (Finset.mem_range.mp hj)
      rw [Finset.mem_filter, Finset.mem_range, hb]
      exact ⟨by rw [← hb] at ht; omega, dvd_mul_right _ _⟩
    · intro i _ j _ hij
      have ht := congrArg Nat.succ hij
      change b i+1=b j+1 at ht
      rw [hb, hb, Nat.mul_right_inj hp.out.ne_zero] at ht
      omega
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨hi, j, hj⟩ := hi
      cases j with
      | zero => simp at hj
      | succ j =>
        refine ⟨j, Finset.mem_range.mpr ((hs j).mp (by omega)), by exact Nat.succ.inj ((hb j).trans hj.symm)⟩

    · intro _ _
      rfl
  have hu := unitTerms h3 (r+1) n (by omega) hn
  rw [Nat.cast_add, Nat.cast_one] at hu
  have hv : V p (3*((r:ℤ)+1)) ((∑ j ∈ Finset.range m, f (b j)) -
      ∑ j ∈ Finset.range m, g j) := by
    rw [← Finset.sum_sub_distrib]
    apply V.sum
    intro j hj
    have ht := Finset.mem_range.mp hj
    exact multipleTerm h3 r j _ (hb j) (by omega)
  rw [← he] at hv
  have ht := hu.add hv
  rw [← add_sub_assoc, ← Finset.sum_add_distrib] at ht
  have hi : ∀ i : ℕ, (if p ∣ i+1 then 0 else f i) +
      (if p ∣ i+1 then f i else 0) = f i := by
    intro i
    split <;> simp
  change V p _ ((∑ i ∈ Finset.range n, ((if p ∣ i+1 then 0 else f i) + (if p ∣ i+1 then f i else 0))) - ∑ j ∈ Finset.range m, g j) at ht
  simp only [hi] at ht
  exact ht

end

theorem main_theorem : ∀ p r : ℕ, p.Prime → p > 3 → r ≥ 1 →
    Congruent p (4 * r) (S ((p ^ r - 1) / 2))
      ((p : ℚ) * S ((p ^ (r - 1) - 1) / 2)) := by
  intro p r hp h3 hr
  apply reduction hp h3 hr
  letI : Fact p.Prime := ⟨hp⟩
  cases r with
  | zero => omega
  | succ r =>
    have ht := recurrence h3 r
    rcases ht with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · right
      simpa using h

lemma hypotheses_satisfiable : ∃ p r : ℕ, p.Prime ∧ p > 3 ∧ r ≥ 1 := by
  exact ⟨5, 1, by decide, by decide, by decide⟩

lemma S_zero : S 0 = 1 := by norm_num [S]

lemma S_one : S 1 = 21 / 16 := by
  norm_num [S, Finset.sum_range_succ, Nat.choose]

lemma unitVal (p n : ℕ) (h : ¬ p ∣ n) : padicValRat p n = 0 := by
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd h, Nat.cast_zero]

lemma fails_at_three : ¬ Congruent 3 4 (S 1) (3 * S 0) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [S_one, S_zero, Congruent, show (21:ℚ)/16 - 3*1 = -((↑(3:ℕ):ℚ)^3 / ↑(16:ℕ)) by norm_num,
    padicValRat.neg, padicValRat.div (by norm_num) (by norm_num),
    padicValRat.pow, padicValRat.self (by decide), unitVal 3 16 (by decide)]
  norm_num

lemma valuation_at_five : padicValRat 5 (S 2 - 5 * S 0) = 4 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [show S 2 - 5 * S 0 = -((↑(5:ℕ):ℚ)^4 * ↑(23:ℕ) / ↑(4096:ℕ)) by
        norm_num [S, Finset.sum_range_succ, Nat.choose],
    padicValRat.neg, padicValRat.div (by norm_num) (by norm_num),
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow,
    padicValRat.self (by decide), unitVal 5 23 (by decide), unitVal 5 4096 (by decide)]
  norm_num

end P058
