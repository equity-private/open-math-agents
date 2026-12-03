import OMAStatements.S_mo_458299
import Mathlib
open OMA.S_mo_458299 Finset

theorem OMA.solution : type_of% @OMA.S_mo_458299.main := by
  intro M N P _ _ _ T
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  simp only [pow_two, dot, sum_mul, mul_sum]
  repeat' (apply sum_congr rfl; intro _ _)
  ring
