-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Defs.Cone
public import PhantomEpistasis.Defs.Population
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Mixed signs in the dominance architecture

In both random constructions, exactly one allele on each haplotype is a fair coin.
We integrate out these coins before conditioning on any event involving the tags.
-/

public noncomputable section

namespace PhantomEpistasis

open Finset

/-! ## The two supported states on each haplotype -/

private theorem sumTwoBits (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ w, f w = f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm f, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rfl

private theorem sumThreeBits (f : (Fin 3 → Fin 2) → ℝ) :
    ∑ w, f w =
      (f ![0, 0, 0] + f ![0, 0, 1] + (f ![0, 1, 0] + f ![0, 1, 1])) +
      (f ![1, 0, 0] + f ![1, 0, 1] + (f ![1, 1, 0] + f ![1, 1, 1])) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 3 => Fin 2)) f, Fintype.sum_prod_type,
    Fin.sum_univ_two, sumTwoBits, sumTwoBits]
  rfl

private def rhState (h : Hap) (t : Fin 2) : Fin 2 → Fin 2 :=
  if h = (0, 0) then ![0, t] else if h = (0, 1) then ![t, 0]
  else if h = (1, 0) then ![t, 1] else ![1, t]

private def k3State (h : Hap) (t : Fin 2) : Fin 3 → Fin 2 :=
  if h = (0, 0) then ![0, t, 0] else if h = (0, 1) then ![t, 0, 0]
  else if h = (1, 0) then ![t, 1, 0] else ![1, t, 1]

variable {Ω : Type} [Fintype Ω] {p : Hap → ℝ} {ν : Hap → Ω → ℝ} {s : Hap → Fin 2 → Ω}

private def TwoStates (p : Hap → ℝ) (ν : Hap → Ω → ℝ) (s : Hap → Fin 2 → Ω) : Prop :=
  ∀ h (f : Ω → ℝ), (∑ w, ν h w * f w) = p h / 2 * (f (s h 0) + f (s h 1))

private theorem rhSupport (p : Hap → ℝ) : TwoStates p (bernoulliLaw p rhombusQ) rhState := by
  rintro ⟨i, j⟩ f
  rw [sumTwoBits]
  fin_cases i <;> fin_cases j <;>
    norm_num [bernoulliLaw, Fin.prod_univ_two, rhombusQ, hapVec, rhState] <;> ring

private theorem k3Support (p : Hap → ℝ) : TwoStates p (bernoulliLaw p k3Q) k3State := by
  rintro ⟨i, j⟩ f
  rw [sumThreeBits]
  fin_cases i <;> fin_cases j <;>
    norm_num [bernoulliLaw, Fin.prod_univ_three, k3Q, hapVec, k3State] <;> ring

/-! ## Conditioning on the two tags -/

private def avg (s : Hap → Fin 2 → Ω) (y : Hap → Ω → Hap → Ω → ℝ) (h k : Hap) : ℝ :=
  (y h (s h 0) k (s k 0) + y h (s h 0) k (s k 1) +
    (y h (s h 1) k (s k 0) + y h (s h 1) k (s k 1))) / 4

private def pool (p : Hap → ℝ) (E : Hap → Hap → Prop) [DecidableRel E] (m : Hap → Hap → ℝ) : ℝ :=
  (∑ h, ∑ k, if E h k then p h * p k * m h k else 0) /
    (∑ h, ∑ k, if E h k then p h * p k else 0)

private theorem sumStates (hs : TwoStates p ν s) (E : Hap → Hap → Prop) [DecidableRel E]
    (y : Hap → Ω → Hap → Ω → ℝ) :
    (∑ h, ∑ w, ∑ k, ∑ z, if E h k then ν h w * ν k z * y h w k z else 0) =
      ∑ h, ∑ k, if E h k then p h * p k * avg s y h k else 0 := by
  apply sum_congr rfl
  intro h _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  by_cases he : E h k
  · simp only [he, ↓reduceIte, mul_assoc, ← mul_sum, hs h, hs k, avg]
    ring
  · simp [he]

private theorem expPool (hs : TwoStates p ν s) (E : Hap → Hap → Prop) [DecidableRel E]
    (y : Hap → Ω → Hap → Ω → ℝ) :
    condExp ν E y = pool p E (avg s y) := by
  have den := sumStates hs E (fun _ _ _ _ => 1)
  norm_num only [avg, mul_one] at den
  unfold condExp probEv pool
  rw [sumStates hs, den]

/-- If every admissible diplotype has the same mean, conditioning preserves it. -/
private theorem poolConst (hp : InteriorSimplex p) {E : Hap → Hap → Prop} [DecidableRel E]
    {m : Hap → Hap → ℝ} {c : ℝ} (hw : ∃ h k, E h k)
    (hc : ∀ h k, E h k → m h k = c) : pool p E m = c := by
  let w (h k : Hap) := if E h k then p h * p k else 0
  have wn (h k : Hap) : 0 ≤ w h k := by
    unfold w
    split
    · exact (mul_pos (hp.1 h) (hp.1 k)).le
    · exact le_rfl
  obtain ⟨a, b, hab⟩ := hw
  have hd : 0 < ∑ h, ∑ k, w h k := by
    refine sum_pos' (fun h _ => sum_nonneg (fun k _ => wn h k)) ⟨a, mem_univ _, ?_⟩
    refine sum_pos' (fun k _ => wn a k) ⟨b, mem_univ _, ?_⟩
    simpa [w, hab] using mul_pos (hp.1 a) (hp.1 b)
  unfold pool
  apply (div_eq_iff hd.ne').mpr
  simp only [mul_sum]
  refine sum_congr rfl (fun h _ => sum_congr rfl (fun k _ => ?_))
  by_cases he : E h k
  · simp [w, he, hc h k he, mul_comm]
  · simp [w, he]

private theorem sumHap (f : Hap → ℝ) :
    ∑ h, f h = f (0, 0) + f (0, 1) + (f (1, 0) + f (1, 1)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

/-- At the double heterozygote the two phase classes have weights θ and 1 − θ. -/
private theorem poolCenter (hp : InteriorSimplex p) (m : Hap → Hap → ℝ) :
    pool p (fun h k => geno h k = (1, 1)) m =
      theta p * pool p IsCis m + (1 - theta p) * pool p IsTrans m := by
  have ha := mul_pos (hp.1 (0, 0)) (hp.1 (1, 1))
  have hb := mul_pos (hp.1 (0, 1)) (hp.1 (1, 0))
  simp +decide [pool, sumHap, theta]
  rw [mul_comm (p (1, 1)) (p (0, 0)), mul_comm (p (1, 0)) (p (0, 1))]
  generalize p (0, 0) * p (1, 1) = a at ha ⊢
  generalize p (0, 1) * p (1, 0) = b at hb ⊢
  field_simp
  ring

private theorem expCenter (hp : InteriorSimplex p) (hs : TwoStates p ν s)
    (y : Hap → Ω → Hap → Ω → ℝ) :
    cellMean ν y (1, 1) =
      theta p * condExp ν IsCis y + (1 - theta p) * condExp ν IsTrans y := by
  simp only [cellMean, expPool hs, poolCenter hp]

/-- Total variance includes the between-phase contribution. -/
private theorem varCenter (hp : InteriorSimplex p) (hs : TwoStates p ν s)
    (y : Hap → Ω → Hap → Ω → ℝ) (σ : ℝ) :
    cellVar ν y σ (1, 1) =
      theta p * condVar ν IsCis y σ + (1 - theta p) * condVar ν IsTrans y σ +
        theta p * (1 - theta p) * phaseContrast ν y ^ 2 := by
  unfold cellVar
  rw [expCenter hp hs, ← cellMean, expCenter hp hs]
  unfold condVar phaseContrast
  ring

/-- First and second genetic moments at a single ordered diplotype. -/
private def Fits (s : Hap → Fin 2 → Ω) (y : Hap → Ω → Hap → Ω → ℝ) (h k : Hap) (m v : ℝ) : Prop :=
  avg s y h k = m ∧ avg s (fun a w b z => y a w b z ^ 2) h k = m ^ 2 + v

private theorem eventMoments (hp : InteriorSimplex p) (hs : TwoStates p ν s)
    {E : Hap → Hap → Prop} [DecidableRel E] {y : Hap → Ω → Hap → Ω → ℝ} {m v : ℝ}
    (σ : ℝ) (hw : ∃ h k, E h k) (hf : ∀ h k, E h k → Fits s y h k m v) :
    condExp ν E y = m ∧ condVar ν E y σ = σ + v := by
  have hmean : condExp ν E y = m := by
    rw [expPool hs]
    exact poolConst hp hw (fun h k he => (hf h k he).1)
  refine ⟨hmean, ?_⟩
  unfold condVar
  rw [hmean, expPool hs, poolConst hp hw (c := m ^ 2 + v + σ)]
  · ring
  · intro h k he
    rw [← (hf h k he).2]
    unfold avg
    ring

section Dominance

variable {K : ℕ} {law : Hap → (Fin K → Fin 2) → ℝ}
  {state : Hap → Fin 2 → Fin K → Fin 2} {μ : ℝ} {a d : Fin K → ℝ}

private theorem Fits.swap {h k : Hap} {m v : ℝ}
    (hf : Fits state (domValue μ a d) h k m v) : Fits state (domValue μ a d) k h m v := by
  have swap (w z : Fin K → Fin 2) :
      domValue μ a d k w h z = domValue μ a d h z k w := by
    simp only [domValue, add_comm]
  unfold Fits avg at *
  simp only [swap]
  constructor
  · exact Eq.trans (by ring) hf.1
  · exact Eq.trans (by ring) hf.2

/-- The two orders of the same diplotype have identical moments. -/
private theorem pairMoments (hp : InteriorSimplex p) (hs : TwoStates p law state)
    (σ : ℝ) (E : Hap → Hap → Prop) [DecidableRel E] (h k : Hap) {m v : ℝ}
    (he : ∀ i j, E i j ↔ (i = h ∧ j = k) ∨ (i = k ∧ j = h))
    (hf : Fits state (domValue μ a d) h k m v) :
    condExp law E (domValue μ a d) = m ∧ condVar law E (domValue μ a d) σ = σ + v := by
  refine eventMoments hp hs σ ⟨h, k, (he h k).mpr (.inl ⟨rfl, rfl⟩)⟩ ?_
  intro i j hij
  rcases (he i j).mp hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hf
  · exact hf.swap

private theorem cornerVar (hp : InteriorSimplex p) (hs : TwoStates p law state)
    (σ : ℝ) (h : Hap) {m v : ℝ} (hf : Fits state (domValue μ a d) h h m v) :
    cellVar law (domValue μ a d) σ (geno h h) = σ + v := by
  have corner : ∀ x i j : Hap, geno i j = geno x x → i = x ∧ j = x := by decide
  refine (eventMoments hp hs (E := fun i j => geno i j = geno h h) (m := m) σ
    ⟨h, h, rfl⟩ ?_).2
  intro i j hij
  obtain ⟨rfl, rfl⟩ := corner h i j hij
  exact hf

end Dominance

/-- Matching the corner variances to their respective phases leaves only the
between-phase term in the variance contrast. -/
private theorem matchedContrast (hp : InteriorSimplex p) (hs : TwoStates p ν s)
    (y : Hap → Ω → Hap → Ω → ℝ) (σ c t : ℝ)
    (hc : condVar ν IsCis y σ = c) (ht : condVar ν IsTrans y σ = t)
    (h00 : cellVar ν y σ (0, 0) = c) (h11 : cellVar ν y σ (2, 2) = c)
    (h01 : cellVar ν y σ (0, 2) = t) (h10 : cellVar ν y σ (2, 0) = t) :
    dVar (theta p) (cellVar ν y σ) =
      phaseContrast ν y ^ 2 * theta p * (1 - theta p) := by
  unfold dVar
  rw [varCenter hp hs, hc, ht, h00, h11, h01, h10]
  ring

private theorem pureW (θ dd : ℝ) :
    Wvec θ (saturated 0 0 0 0 0 (-dd) 0 0 0) = ![0, 0, 0, 0, dd * (2 * θ - 1)] := by
  funext i
  fin_cases i <;> norm_num [Wvec, W1, W2, W3, W4, W5, saturated] <;> ring

/-! ## The unadjusted rhombus -/

private def rhValue (dd : ℝ) := domValue 0 0 ![dd, -dd]

private theorem rhCis (hp : InteriorSimplex p) (dd σ : ℝ) :
    condExp (bernoulliLaw p rhombusQ) IsCis (rhValue dd) = dd / 2 ∧
      condVar (bernoulliLaw p rhombusQ) IsCis (rhValue dd) σ = σ + dd ^ 2 / 4 := by
  apply pairMoments hp (rhSupport p) σ IsCis (0, 0) (1, 1) (fun _ _ => Iff.rfl)
  norm_num [Fits, avg, domValue, rhState, Fin.sum_univ_two]
  constructor <;> ring

private theorem rhTrans (hp : InteriorSimplex p) (dd σ : ℝ) :
    condExp (bernoulliLaw p rhombusQ) IsTrans (rhValue dd) = -dd / 2 ∧
      condVar (bernoulliLaw p rhombusQ) IsTrans (rhValue dd) σ = σ + dd ^ 2 / 4 := by
  apply pairMoments hp (rhSupport p) σ IsTrans (0, 1) (1, 0) (fun _ _ => Iff.rfl)
  norm_num [Fits, avg, domValue, rhState, Fin.sum_univ_two]
  constructor <;> ring

private theorem rhCorner (hp : InteriorSimplex p) (dd σ : ℝ) (h : Hap) :
    cellVar (bernoulliLaw p rhombusQ) (rhValue dd) σ (geno h h) = σ + dd ^ 2 / 4 := by
  apply cornerVar hp (rhSupport p) σ h (m := if h.1 = h.2 then -dd / 2 else dd / 2)
  rcases h with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [Fits, avg, domValue, rhState, Fin.sum_univ_two] <;> constructor <;> ring

/-- Opposite dominance effects cancel on the edges and separate the two phases. -/
theorem thm4_rhombus_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (dd σε2 : ℝ) (hd : 0 < dd) :
    domW (theta p) rhombusQ ![dd, -dd] = ![0, 0, 0, 0, dd * (2 * theta p - 1)] ∧
      Wvec (theta p) (saturated 0 0 0 0 0 (-dd) 0 0 0) = ![0, 0, 0, 0, dd * (2 * theta p - 1)] ∧
      phaseContrast (bernoulliLaw p rhombusQ) (domValue 0 0 ![dd, -dd]) = dd ∧
      dVar (theta p) (cellVar (bernoulliLaw p rhombusQ) (domValue 0 0 ![dd, -dd]) σε2) =
        dd ^ 2 * theta p * (1 - theta p) ∧
      0 < dd ^ 2 * theta p * (1 - theta p) := by
  obtain ⟨mc, vc⟩ := rhCis hp dd σε2
  obtain ⟨mt, vt⟩ := rhTrans hp dd σε2
  have phase : phaseContrast (bernoulliLaw p rhombusQ) (rhValue dd) = dd := by
    rw [phaseContrast, mc, mt]
    ring
  refine ⟨?_, pureW _ _, phase, ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [domW, Fin.sum_univ_two, rhombusQ, hapVec]
    ring
  · have corners := rhCorner hp dd σε2
    have hv := matchedContrast hp (rhSupport p) (rhValue dd) σε2 _ _ vc vt
      (corners (0, 0)) (corners (1, 1)) (corners (0, 1)) (corners (1, 0))
    rw [phase] at hv
    exact hv
  · have ha := mul_pos (hp.1 (0, 0)) (hp.1 (1, 1))
    have hb := mul_pos (hp.1 (0, 1)) (hp.1 (1, 0))
    have ht : theta p < 1 := (div_lt_one (add_pos ha hb)).mpr (lt_add_of_pos_right _ hb)
    exact mul_pos (mul_pos (pow_pos hd _) (div_pos ha (add_pos ha hb))) (sub_pos.mpr ht)

/-! ## The three-variant construction -/

private def k3Value := domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]

private def k3Mean (g : Cell) : ℝ := -((g.1.val : ℝ) * g.2.val)

/-- The genetic variance is 3/4 when both haplotypes belong to {01, 10}.
Pairing either of them with 11 gives variance 5/4 on the two upper edges. -/
private def k3Variance (h k : Hap) : ℝ :=
  if h.1 ≠ h.2 ∧ k.1 ≠ k.2 then 3 / 4
  else if (geno h k).1.val * (geno h k).2.val = 2 then 5 / 4 else 1 / 4

private theorem k3Fits (h k : Hap) :
    Fits k3State k3Value h k (k3Mean (geno h k)) (k3Variance h k) := by
  rcases h with ⟨a, b⟩
  rcases k with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Fits, avg, k3Value, domValue, Fin.sum_univ_three, k3State,
      k3Mean, k3Variance, geno]

private theorem k3Diplotype (hp : InteriorSimplex p) (h k : Hap) :
    condExp (bernoulliLaw p k3Q) (fun i j => i = h ∧ j = k) k3Value = k3Mean (geno h k) := by
  rw [expPool (k3Support p)]
  apply poolConst hp ⟨h, k, rfl, rfl⟩
  rintro i j ⟨rfl, rfl⟩
  exact (k3Fits i j).1

private theorem k3Cells (hp : InteriorSimplex p) :
    cellMean (bernoulliLaw p k3Q) k3Value = saturated 0 0 0 0 0 (-1) 0 0 0 := by
  have full : ∀ g : Cell, ∃ h k, geno h k = g := by decide
  funext g
  rw [cellMean, expPool (k3Support p)]
  apply poolConst hp (full g)
  intro h k he
  rw [(k3Fits h k).1, he]
  simp [k3Mean, saturated]

private theorem k3Cis (hp : InteriorSimplex p) (σ : ℝ) :
    condExp (bernoulliLaw p k3Q) IsCis k3Value = -1 ∧
      condVar (bernoulliLaw p k3Q) IsCis k3Value σ = σ + 1 / 4 := by
  simpa [k3Mean, k3Variance, geno, k3Value] using
    pairMoments hp (k3Support p) σ IsCis (0, 0) (1, 1) (fun _ _ => Iff.rfl)
      (k3Fits (0, 0) (1, 1))

private theorem k3Trans (hp : InteriorSimplex p) (σ : ℝ) :
    condExp (bernoulliLaw p k3Q) IsTrans k3Value = -1 ∧
      condVar (bernoulliLaw p k3Q) IsTrans k3Value σ = σ + 3 / 4 := by
  simpa [k3Mean, k3Variance, geno, k3Value] using
    pairMoments hp (k3Support p) σ IsTrans (0, 1) (1, 0) (fun _ _ => Iff.rfl)
      (k3Fits (0, 1) (1, 0))

private theorem k3Corner (hp : InteriorSimplex p) (σ : ℝ) (h : Hap) :
    cellVar (bernoulliLaw p k3Q) k3Value σ (geno h h) = σ + k3Variance h h :=
  cornerVar hp (k3Support p) σ h (k3Fits h h)

private theorem k3Edge (hp : InteriorSimplex p) (σ : ℝ) (g : Cell) (h k : Hap)
    (he : ∀ i j, geno i j = g ↔ (i = h ∧ j = k) ∨ (i = k ∧ j = h)) :
    cellVar (bernoulliLaw p k3Q) k3Value σ g = σ + k3Variance h k :=
  (pairMoments hp (k3Support p) σ (fun i j => geno i j = g) h k he (k3Fits h k)).2

/-- Three variants reproduce the cell means and remove both contrasts, while
the upper edges retain larger genetic variance. -/
theorem thm4_K3_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (σε2 : ℝ) :
    (∀ h h', condExp (bernoulliLaw p k3Q) (fun a b => a = h ∧ b = h')
        (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) =
          -(((geno h h').1.val : ℝ) * (geno h h').2.val)) ∧
      cellMean (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) =
        saturated 0 0 0 0 0 (-1) 0 0 0 ∧
      condExp (bernoulliLaw p k3Q) IsCis (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) = -1 ∧
      condExp (bernoulliLaw p k3Q) IsTrans (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) = -1 ∧
      condVar (bernoulliLaw p k3Q) IsCis (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2 =
        σε2 + 1 / 4 ∧
      condVar (bernoulliLaw p k3Q) IsTrans (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2 =
        σε2 + 3 / 4 ∧
      cellVar (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2 (0, 0) =
        σε2 + 1 / 4 ∧
      cellVar (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2 (2, 2) =
        σε2 + 1 / 4 ∧
      cellVar (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2 (0, 2) =
        σε2 + 3 / 4 ∧
      cellVar (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2 (2, 0) =
        σε2 + 3 / 4 ∧
      phaseContrast (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) = 0 ∧
      dVar (theta p) (cellVar (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2) =
        0 ∧
      W5 (theta p) (cellMean (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0])) =
        2 * theta p - 1 ∧
      cellVar (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2 (1, 2) =
        σε2 + 5 / 4 ∧
      cellVar (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2 (2, 1) =
        σε2 + 5 / 4 := by
  obtain ⟨mc, vc⟩ := k3Cis hp σε2
  obtain ⟨mt, vt⟩ := k3Trans hp σε2
  have corners := k3Corner hp σε2
  have phase : phaseContrast (bernoulliLaw p k3Q) k3Value = 0 := by
    rw [phaseContrast, mc, mt, sub_self]
  have hv := matchedContrast hp (k3Support p) k3Value σε2 _ _ vc vt
    (corners (0, 0)) (corners (1, 1)) (corners (0, 1)) (corners (1, 0))
  rw [phase, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_mul] at hv
  have hw : W5 (theta p) (cellMean (bernoulliLaw p k3Q) k3Value) = 2 * theta p - 1 := by
    rw [k3Cells hp]
    simpa [Wvec] using congrFun (pureW (theta p) 1) 4
  exact ⟨k3Diplotype hp, k3Cells hp, mc, mt, vc, vt, corners (0, 0), corners (1, 1),
    corners (0, 1), corners (1, 0), phase, hv, hw,
    k3Edge hp σε2 (1, 2) (0, 1) (1, 1) (by decide),
    k3Edge hp σε2 (2, 1) (1, 0) (1, 1) (by decide)⟩

/-! ## Deterministic copy counts -/

/-- Haplotype copy counts and their heterozygosity indicators recover the genotype product. -/
theorem thm4_K4_identity_proof (h h' : Hap) :
    2 * (copyCount h h' (1, 1) : ℝ) +
        1 / 2 * (-(if copyCount h h' (0, 0) = 1 then 1 else 0) +
          (if copyCount h h' (0, 1) = 1 then 1 else 0) +
          (if copyCount h h' (1, 0) = 1 then 1 else 0) -
          (if copyCount h h' (1, 1) = 1 then 1 else 0)) =
      ((geno h h').1.val : ℝ) * (geno h h').2.val := by
  rcases h with ⟨a, b⟩
  rcases h' with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [copyCount, geno]

end PhantomEpistasis
