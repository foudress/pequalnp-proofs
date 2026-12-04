import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16342_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [12, 0]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 11]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16342_aux

theorem PEqualNP.Outside.L_lib_16342 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432801178783449098 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16342_aux.witness, PEqualNP.Outside.L_lib_16342_aux.basis, by decide, ?_⟩
  decide +kernel
