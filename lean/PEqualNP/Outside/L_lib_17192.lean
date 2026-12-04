import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17192_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17192_aux

theorem PEqualNP.Outside.L_lib_17192 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445914067068847445 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17192_aux.witness, PEqualNP.Outside.L_lib_17192_aux.basis, by decide, ?_⟩
  decide +kernel
