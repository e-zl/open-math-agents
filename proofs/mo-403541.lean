import OMAStatements.S_mo_403541

open OMA.S_mo_403541

theorem OMA.solution : type_of% @OMA.S_mo_403541.main := by
  refine ⟨by norm_num [evenWord], ?_, ?_⟩
  · intro u v hu hv
    unfold evenWord at *
    rw [List.length_append]
    omega
  · exact ⟨[()], [(), ()], [()], by decide, by norm_num [evenWord], by norm_num [evenWord], by norm_num [evenWord]⟩
