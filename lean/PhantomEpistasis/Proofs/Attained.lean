-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.Details
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith

/-! # The dominance-robust distance is attained

The cone is described by its Gram condition. Together with the two squared diagonals, which Euler's inequality bounds, the vectors of cost at most that of `0`
form a compact set, so the continuous cost has a minimum. -/

public noncomputable section

namespace PhantomEpistasis

open Finset Matrix

/-- The cost `(v - w)ᵀ Σ_W⁻¹ (v - w)` of a vector `w`. -/
@[expose] def coneCost (p : Hap → ℝ) (w : Fin 5 → ℝ) : ℝ := (vEpi (theta p) - w) ⬝ᵥ ((SigmaW p)⁻¹ *ᵥ (vEpi (theta p) - w))

/-- Vectors of one sign with squared diagonals that satisfy the Gram condition and Euler's inequality. -/
@[expose] def coneWitness (θ : ℝ) : Set ((Fin 5 → ℝ) × ℝ × ℝ) :=
  {z | ((∀ i, 0 ≤ z.1 i) ∨ (∀ i, z.1 i ≤ 0)) ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧ |2 * z.1 4| = θ * z.2.1 + (1 - θ) * z.2.2 ∧
    (gramMat |z.1 0| |z.1 1| |z.1 2| |z.1 3| z.2.1 z.2.2).PosSemidef ∧ z.2.1 + z.2.2 ≤ |z.1 0| + |z.1 1| + |z.1 2| + |z.1 3|}

theorem mem_cone_iff {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (w : Fin 5 → ℝ) : w ∈ Kquad θ ↔ ∃ l, (w, l) ∈ coneWitness θ := by
  constructor
  · intro hw
    obtain ⟨l1, l2, hl1, hl2, h5, hG, hE⟩ := thm4_gram_proof θ h0 h1 w hw
    refine ⟨(l1, l2), ?_, hl1, hl2, h5, hG, hE⟩
    rcases hw with hw | hw
    · exact Or.inl ((thm4_uniform_sign_proof θ h0 h1 w).1 hw)
    · exact Or.inr ((thm4_uniform_sign_proof θ h0 h1 w).2 hw)
  · rintro ⟨⟨l1, l2⟩, hs, hl1, hl2, h5, hG, _⟩
    obtain ⟨q, d, hq, hd, rfl⟩ := thm4_gram_converse_proof θ h0 h1 w hs l1 l2 hl1 hl2 h5 hG
    exact domW_mem_cone θ q d hq hd

theorem coneWitness_closed (θ : ℝ) : IsClosed (coneWitness θ) := by
  have hc (i : Fin 5) : Continuous fun z : (Fin 5 → ℝ) × ℝ × ℝ => z.1 i := (continuous_apply i).comp continuous_fst
  have ha (i : Fin 5) : Continuous fun z : (Fin 5 → ℝ) × ℝ × ℝ => |z.1 i| := (hc i).abs
  have hG : Continuous fun z : (Fin 5 → ℝ) × ℝ × ℝ => gramMat |z.1 0| |z.1 1| |z.1 2| |z.1 3| z.2.1 z.2.2 := by
    refine continuous_matrix fun i j => ?_
    have h0 := ha 0
    have h1 := ha 1
    have h2 := ha 2
    have h3 := ha 3
    fin_cases i <;> fin_cases j <;> simp [gramMat] <;> fun_prop
  have hpos : IsClosed {z : (Fin 5 → ℝ) × ℝ × ℝ | ∀ i, 0 ≤ z.1 i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (hc i)
  have hneg : IsClosed {z : (Fin 5 → ℝ) × ℝ × ℝ | ∀ i, z.1 i ≤ 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (hc i) continuous_const
  have e4 : IsClosed {z : (Fin 5 → ℝ) × ℝ × ℝ | |2 * z.1 4| = θ * z.2.1 + (1 - θ) * z.2.2} :=
    isClosed_eq ((continuous_const.mul (hc 4)).abs) (by fun_prop)
  have e5 : IsClosed {z : (Fin 5 → ℝ) × ℝ × ℝ | (gramMat |z.1 0| |z.1 1| |z.1 2| |z.1 3| z.2.1 z.2.2).PosSemidef} :=
    (posSemidef_is_closed (n := Fin 3) (𝕜 := ℝ)).preimage hG
  have e6 : IsClosed {z : (Fin 5 → ℝ) × ℝ × ℝ | z.2.1 + z.2.2 ≤ |z.1 0| + |z.1 1| + |z.1 2| + |z.1 3|} :=
    isClosed_le (by fun_prop) ((((ha 0).add (ha 1)).add (ha 2)).add (ha 3))
  have e2 : IsClosed {z : (Fin 5 → ℝ) × ℝ × ℝ | 0 ≤ z.2.1} := isClosed_le continuous_const (by fun_prop)
  have e3 : IsClosed {z : (Fin 5 → ℝ) × ℝ × ℝ | 0 ≤ z.2.2} := isClosed_le continuous_const (by fun_prop)
  exact (hpos.union hneg).inter (e2.inter (e3.inter (e4.inter (e5.inter e6))))

theorem coneCost_continuous (p : Hap → ℝ) : Continuous (coneCost p) := by
  unfold coneCost
  exact (continuous_const.sub continuous_id).dotProduct (continuous_const.matrix_mulVec (continuous_const.sub continuous_id))

/-- Each coordinate of a vector is bounded by its cost. -/
theorem coordinate_bound {p : Hap → ℝ} (hp : InteriorSimplex p) (w : Fin 5 → ℝ) (i : Fin 5) :
    (vEpi (theta p) i - w i) ^ 2 ≤ SigmaW p i i * coneCost p w := by
  have h := contrast_lower hp (vEpi (theta p) - w) (Pi.single i 1)
  simpa [coneCost, single_dotProduct] using h

theorem thm5B_Squad_attained_proof (p : Hap → ℝ) (hp : InteriorSimplex p) :
    (SigmaW p).PosDef ∧ IsLeast ((fun w => (vEpi (theta p) - w) ⬝ᵥ ((SigmaW p)⁻¹ *ᵥ (vEpi (theta p) - w))) '' Kquad (theta p)) (Squad p) := by
  refine ⟨sigma_positive hp, ?_⟩
  obtain ⟨h0, h1, _⟩ := Efficiency.theta_bounds hp
  let S := coneWitness (theta p) ∩ {z | coneCost p z.1 ≤ coneCost p 0}
  have hclosed : IsClosed S := (coneWitness_closed _).inter (isClosed_le ((coneCost_continuous p).comp continuous_fst) continuous_const)
  have hzero : ∃ l, ((0 : Fin 5 → ℝ), l) ∈ coneWitness (theta p) := (mem_cone_iff h0.le h1.le 0).mp (Efficiency.cone_inhabited _)
  obtain ⟨l0, hl0⟩ := hzero
  have hne : S.Nonempty := ⟨(0, l0), hl0, le_refl (coneCost p 0)⟩
  let B : Fin 5 → ℝ := fun i => |vEpi (theta p) i| + Real.sqrt (SigmaW p i i * coneCost p 0)
  have hB (w : Fin 5 → ℝ) (hw : coneCost p w ≤ coneCost p 0) (i : Fin 5) : |w i| ≤ B i := by
    have hd : 0 ≤ SigmaW p i i := ((sigma_positive hp).posSemidef.diag_nonneg (i := i))
    have h2 := Real.abs_le_sqrt ((coordinate_bound hp w i).trans (mul_le_mul_of_nonneg_left hw hd))
    have h3 := abs_sub_abs_le_abs_sub (w i) (vEpi (theta p) i)
    rw [abs_sub_comm] at h3
    change |w i| ≤ |vEpi (theta p) i| + Real.sqrt (SigmaW p i i * coneCost p 0)
    linarith
  let M : ℝ := B 0 + B 1 + B 2 + B 3
  have hcompact : IsCompact S := by
    refine IsCompact.of_isClosed_subset ((isCompact_univ_pi fun i => isCompact_Icc (a := -B i) (b := B i)).prod
      ((isCompact_Icc (a := (0 : ℝ)) (b := M)).prod (isCompact_Icc (a := (0 : ℝ)) (b := M)))) hclosed ?_
    rintro ⟨w, l1, l2⟩ ⟨⟨_, hl1, hl2, _, _, hE⟩, hw⟩
    have b0 := hB w hw 0
    have b1 := hB w hw 1
    have b2 := hB w hw 2
    have b3 := hB w hw 3
    simp only at hl1 hl2 hE
    refine ⟨fun i _ => abs_le.mp (hB w hw i), ⟨hl1, ?_⟩, ⟨hl2, ?_⟩⟩ <;> simp only [M] <;> linarith
  obtain ⟨⟨w, l⟩, hz, hmin⟩ := hcompact.exists_isMinOn hne ((coneCost_continuous p).comp continuous_fst).continuousOn
  have hwK : w ∈ Kquad (theta p) := (mem_cone_iff h0.le h1.le w).mpr ⟨l, hz.1⟩
  have hle (u : Fin 5 → ℝ) (hu : u ∈ Kquad (theta p)) : coneCost p w ≤ coneCost p u := by
    rcases le_total (coneCost p u) (coneCost p 0) with h | h
    · obtain ⟨m, hm⟩ := (mem_cone_iff h0.le h1.le u).mp hu
      exact hmin (show (u, m) ∈ S from ⟨hm, h⟩)
    · exact hz.2.trans h
  have hleast : IsLeast (coneCost p '' Kquad (theta p)) (coneCost p w) := ⟨⟨w, hwK, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hle u hu⟩
  have hS : Squad p = coneCost p w := hleast.csInf_eq
  rw [hS]
  exact hleast

end PhantomEpistasis
