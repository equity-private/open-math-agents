import OMAStatements.S_oeis_a279419

theorem OMA.solution : type_of% @OMA.S_oeis_a279419.main := by
  refine Set.infinite_iff_exists_gt.2 fun N => ⟨2310 * N + 478, ⟨⟨⟨1155 * N + 239, by omega⟩, ?_⟩,
    Or.inr ⟨⟨1155 * N + 239, by omega⟩, ?_⟩⟩, by omega⟩ <;> rintro ⟨p, _, hp, hm, ha⟩ <;>
    have := hp.eq_one_or_self_of_dvd 3 <;> have := hm.eq_one_or_self_of_dvd 3 <;>
    have := ha.eq_one_or_self_of_dvd 3 <;> have := hp.eq_one_or_self_of_dvd 5 <;>
    have := hm.eq_one_or_self_of_dvd 5 <;> have := hp.eq_one_or_self_of_dvd 7 <;>
    have := hm.eq_one_or_self_of_dvd 11 <;>
    obtain _ | _ | _ : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := (by omega) <;> omega
