import OMAStatements.S_mo_314668
import Mathlib
open OMA.S_mo_314668

theorem OMA.solution : type_of% @OMA.S_mo_314668.main := by
  intro K G _ _ _
  have h1 (w : G →ₗ[K] G →ₗ[K] K) (ha : ∀ x, w x x = 0) (hc : Closed w) :
      ∃ b, IsExtension b ∧ ∀ x y, b x y = extBracket w x y := by
    refine ⟨LinearMap.mk₂ K (extBracket w) ?_ ?_ ?_ ?_, ⟨fun _ _ => rfl, fun _ _ => ?_, fun _ _ => ?_,
      fun _ => ?_, fun _ _ _ => Prod.ext (lie_jacobi _ _ _) (hc _ _ _)⟩, fun _ _ => rfl⟩ <;> intros <;>
      ext <;> simp [extBracket, add_lie, smul_lie, lie_add, lie_smul, ha]
  refine ⟨h1, ?_, ?_, fun w ha hc hn => hn (h1 w ha hc)⟩
  · intro b ⟨hp, hl, hr, ha, hjb⟩
    let i : G →ₗ[K] G × K := (LinearMap.id : G →ₗ[K] G).prod 0
    let w : G →ₗ[K] G →ₗ[K] K :=
      LinearMap.mk₂ K (fun x y => (b (i x) (i y)).2)
        (by simp) (by simp) (by simp) (by simp)
    have hw (x y : G × K) : b x y = extBracket w x y := by
      have hx : x = i x.1 + (0,x.2) := by ext <;> simp [i]
      have hy : y = i y.1 + (0,y.2) := by ext <;> simp [i]
      apply Prod.ext (hp x y)
      change (b x y).2 = (b (i x.1) (i y.1)).2
      conv_lhs => rw [hx, hy]
      simp only [map_add, LinearMap.add_apply, hl, hr, add_zero]
    refine ⟨w, ⟨?_, ?_, hw⟩, ?_⟩
    · intro x; exact congrArg Prod.snd (ha (i x))
    · intro x y z
      have h := hjb (i x) (i y) (i z)
      simp only [hw] at h
      exact congrArg Prod.snd h
    · intro v hv; ext x y
      exact congrArg Prod.snd ((hv.2.2 (i x) (i y)).symm.trans (hw (i x) (i y)))
  · intro w v f; constructor
    · intro h x y; exact (congrArg Prod.snd (h (x,0) (y,0))).symm
    · intro h x y; exact Prod.ext rfl (h x.1 y.1).symm
