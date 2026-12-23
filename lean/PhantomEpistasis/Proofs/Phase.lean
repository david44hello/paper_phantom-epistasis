-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.CellMeans
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

public noncomputable section

namespace PhantomEpistasis
open Finset Matrix

namespace Phase
variable {p : Hap → ℝ} {Ω : Type*} [Fintype Ω]

theorem collapse (law : ChromLaw Ω p)
    (y : Hap → Ω → Hap → Ω → ℝ) (m : Hap → Hap → ℝ)
    (hm : ∀ h k, ∑ ω, ∑ v, law.ν h ω * law.ν k v * y h ω k v = p h * p k * m h k)
    (E : Hap → Hap → Prop) [DecidableRel E] :
    condExp law.ν E y = (∑ h, ∑ k, if E h k then p h * p k * m h k else 0) /
      (∑ h, ∑ k, if E h k then p h * p k else 0) := by
  unfold condExp probEv
  congr 1
  · refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    by_cases hh : E h k <;> simp [hh, hm]
  · refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    by_cases hh : E h k <;> simp [hh, ← mul_sum, ← sum_mul, law.marg]

theorem constant_event (hp : InteriorSimplex p) (law : ChromLaw Ω p)
    (E : Hap → Hap → Prop) [DecidableRel E] (hE : ∃ h k, E h k)
    (f : Cell → ℝ) (g : Cell) (hf : ∀ h k, E h k → geno h k = g) :
    condExp law.ν E (fun h _ k _ => f (geno h k)) = f g := by
  rw [collapse law _ (fun i j => f (geno i j)) (by
    intro i j
    simp only [← sum_mul, ← mul_sum, law.marg])]
  have hpos : 0 < ∑ h, ∑ k, if E h k then p h * p k else 0 := by
    obtain ⟨i,j,hij⟩ := hE
    have hn (h k : Hap) : 0 ≤ if E h k then p h * p k else 0 :=
      ite_nonneg (mul_pos (hp.1 h) (hp.1 k)).le le_rfl
    refine sum_pos' (fun h _ => sum_nonneg fun k _ => hn h k) ⟨i, mem_univ _, ?_⟩
    exact sum_pos' (fun k _ => hn i k) ⟨j, mem_univ _, by
      simpa [hij] using mul_pos (hp.1 i) (hp.1 j)⟩
  rw [div_eq_iff hpos.ne', mul_comm (f g)]
  simp_rw [sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : E i j
  · simp [h, hf i j h]
  · simp [h]

theorem iaa (hp : InteriorSimplex p) (law : ChromLaw Ω p)
    (m : ℝ) (x : Hap → Ω → ℝ) (a : Hap → ℝ)
    (ha : ∀ h, a h = m/2 + (∑ ω, law.ν h ω * x h ω) / p h) :
    IAA (cellMean law.ν (addValue m x)) / 2 =
      (a (0,0) + a (1,1)) - (a (0,1) + a (1,0)) := by
  obtain ⟨h00,_,h02,_,_,_,h20,_,h22⟩ := thm1_cell_means_proof p hp law m x a ha _ rfl
  rw [IAA, h00, h22, h02, h20]
  ring

end Phase

theorem thm3_pure_diploid_proof (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω]
    (law : ChromLaw Ω p) (f : Cell → ℝ) (σε2 θ : ℝ) :
    dVar θ (cellVar law.ν (fun h _ h' _ => f (geno h h')) σε2) = 0 ∧
      phaseContrast law.ν (fun h _ h' _ => f (geno h h')) = 0 := by
  have hgen (g : Cell) : ∃ h k, geno h k = g :=
    (show ∀ g : Cell, ∃ h k, geno h k = g by decide) g
  have hg (g : Cell) (F : Cell → ℝ) := Phase.constant_event hp law
    (fun h k => geno h k = g) (hgen g) F g (fun _ _ h => h)
  have hv (g : Cell) : cellVar law.ν (fun h _ k _ => f (geno h k)) σε2 g = σε2 := by
    unfold cellVar cellMean
    rw [hg g (fun i => f i ^ 2 + σε2), hg g f]
    ring
  constructor
  · rw [dVar, hv, hv, hv, hv, hv]
    ring
  · unfold phaseContrast
    rw [Phase.constant_event hp law IsCis ⟨(0,0),(1,1),by decide⟩ f (1,1) (by decide),
        Phase.constant_event hp law IsTrans ⟨(0,1),(1,0),by decide⟩ f (1,1) (by decide)]
    exact sub_self _

theorem thm3_phase_contrast_proof (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω]
    (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) :
    phaseContrast law.ν (addValue μ0 x) = IAA (cellMean law.ν (addValue μ0 x)) / 2 := by
  let a := fun h => μ0/2 + (∑ ω, law.ν h ω * x h ω) / p h
  have ha : ∀ h, a h = μ0/2 + (∑ ω, law.ν h ω * x h ω) / p h := fun _ => rfl
  rw [phaseContrast, Phase.iaa hp law μ0 x a ha,
    AdditiveModel.conditional hp law μ0 x a ha IsCis,
    AdditiveModel.conditional hp law μ0 x a ha IsTrans]
  have h00 := hp.1 (0,0)
  have h01 := hp.1 (0,1)
  have h10 := hp.1 (1,0)
  have h11 := hp.1 (1,1)
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, IsCis, IsTrans]
  field_simp
  ring

namespace Phase

theorem called_ratio {p : Hap → ℝ} (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω]
    (law : ChromLaw Ω p) (m : ℝ) (x : Hap → Ω → ℝ) (a : Hap → ℝ)
    (ha : ∀ h, a h = m/2 + (∑ ω, law.ν h ω * x h ω) / p h) (s : ℝ) (z : Bool) :
    calledMean law.ν (addValue m x) s z =
      (theta p * switchKernel s true z * (a (0,0) + a (1,1)) +
        (1-theta p)*switchKernel s false z * (a (0,1) + a (1,0))) /
      (theta p * switchKernel s true z + (1-theta p)*switchKernel s false z) := by
  let B := fun h k => switchKernel s (decide (IsCis h k)) z
  have raw : calledMean law.ν (addValue m x) s z =
      (∑ h, ∑ k, if geno h k = (1,1) then p h * p k * B h k * (a h + a k) else 0) /
        (∑ h, ∑ k, if geno h k = (1,1) then p h * p k * B h k else 0) := by
    unfold calledMean
    congr 1
    · refine sum_congr rfl fun h _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      by_cases hh : geno h k = (1,1)
      · simp only [hh, ↓reduceIte, B, mul_right_comm _ (switchKernel _ _ _), ← sum_mul,
          AdditiveModel.pair_moment hp law m x a ha]
      · simp [hh]
    · refine sum_congr rfl fun h _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      by_cases hh : geno h k = (1,1) <;> simp [hh, B, ← sum_mul, ← mul_sum, law.marg]
  rw [raw]
  let Z := p (0,0)*p (1,1) + p (0,1)*p (1,0)
  have hZ : 0 < Z := add_pos (mul_pos (hp.1 _) (hp.1 _)) (mul_pos (hp.1 _) (hp.1 _))
  have ht : 2*Z*theta p = 2*p (0,0)*p (1,1) := by
    rw [mul_assoc, show Z * theta p = p (0,0)*p (1,1) from mul_div_cancel₀ _ hZ.ne']
    ring
  have ht' : 2*Z*(1-theta p) = 2*p (0,1)*p (1,0) := by
    rw [mul_sub,ht]
    unfold Z
    ring
  conv_rhs => rw [← mul_div_mul_left _ _ (show 2*Z ≠ 0 by positivity)]
  simp only [mul_add (2*Z), ← mul_assoc (2*Z), ht, ht']
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, geno, IsCis, B]
  congr 1 <;> ring

end Phase

theorem thm3_switch_error_proof (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω]
    (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) (psw : ℝ) (hpsw0 : 0 ≤ psw)
    (hpsw1 : psw < 1 / 2) (θ' : ℝ) (hθ' : θ' = theta p * (1 - psw) + (1 - theta p) * psw) :
    calledMean law.ν (addValue μ0 x) psw true - calledMean law.ν (addValue μ0 x) psw false =
      theta p * (1 - theta p) * (1 - 2 * psw) / (θ' * (1 - θ')) *
        (IAA (cellMean law.ν (addValue μ0 x)) / 2) := by
  let a := fun h => μ0/2 + (∑ ω, law.ν h ω * x h ω) / p h
  have ha : ∀ h, a h = μ0/2 + (∑ ω, law.ν h ω * x h ω) / p h := fun _ => rfl
  rw [Phase.called_ratio hp law μ0 x a ha, Phase.called_ratio hp law μ0 x a ha,
      Phase.iaa hp law μ0 x a ha]
  simp only [switchKernel, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  obtain ⟨ht,ht',_⟩ := Efficiency.theta_bounds hp
  have hs : 0 < 1-psw := by linarith
  have hc : 0 < θ' := hθ'.symm ▸ add_pos_of_pos_of_nonneg (mul_pos ht hs)
    (mul_nonneg (sub_pos.mpr ht').le hpsw0)
  have htr : 1-θ' = theta p * psw + (1-theta p)*(1-psw) := by rw [hθ']; ring
  have hd : 0 < 1-θ' := by
    rw [htr]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ht.le hpsw0) (mul_pos (sub_pos.mpr ht') hs)
  rw [← hθ', ← htr]
  field_simp
  rw [hθ']
  ring

end PhantomEpistasis
