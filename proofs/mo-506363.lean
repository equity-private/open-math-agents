import OMAStatements.S_mo_506363

open OMA.S_mo_506363 Matrix

namespace MO506363

abbrev Mat := Matrix (Fin 3) (Fin 3) ℚ

def M : Mat := !![1, 0, 0; 1, 1, 0; 0, 0, 1]
def N : Mat := !![1, 0, 0; 0, 1, 0; 0, 1, 1]

def s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
-- Its permutation matrix sends the basis vectors in the order 0 → 1 → 2 → 0.
def cyclePerm : Equiv.Perm (Fin 3) := s.trans t

lemma cycle_inverse : (cyclePerm.permMatrix ℚ)⁻¹ = (cyclePerm⁻¹).permMatrix ℚ :=
  inv_eq_right_inv (by decide +kernel)

lemma conjugate_M : conj cyclePerm M = N := by
  rw [conj, cycle_inverse]
  decide +kernel

lemma facts : AuslanderRegular M ∧ IsBruhat M (s.permMatrix ℚ) ∧ IsBruhat N (t.permMatrix ℚ) := by
  have hinv : M⁻¹ = !![1, 0, 0; -1, 1, 0; 0, 0, 1] := inv_eq_right_inv (by decide +kernel)
  refine ⟨⟨s, !![1, -1, 0; 0, -1, 0; 0, 0, -1], ?_, by rw [hinv]; decide +kernel⟩,
    ⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], !![1, 1, 0; 0, -1, 0; 0, 0, 1], ?_, ?_, ?_, ?_, by decide +kernel⟩,
    !![1, 0, 0; 0, 1, 1; 0, 0, 1], !![1, 0, 0; 0, 1, 1; 0, 0, -1], ?_, ?_, ?_, ?_, by decide +kernel⟩ <;>
    first | (rw [isUnit_iff_ne_zero, det_fin_three]; decide +kernel) | simp [IsUpper, Fin.forall_fin_succ]

end MO506363

open MO506363

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506363.main) := by
  intro h
  have he := h 3 M (by simp [Fin.forall_fin_succ, M]) (by simp [IsLowerUni, Fin.forall_fin_succ, M]) facts.1
    cyclePerm (by rw [conjugate_M]; simp [IsLowerUni, Fin.forall_fin_succ, N]) s t facts.2.1
    (conjugate_M ▸ facts.2.2)
  rw [conj, cycle_inverse] at he
  exact (by decide +kernel :
    s.permMatrix ℚ 1 0 ≠ (cyclePerm.permMatrix ℚ * t.permMatrix ℚ * (cyclePerm⁻¹).permMatrix ℚ) 1 0)
    (congrArg (· 1 0) he)
