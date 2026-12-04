import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16997_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16997_aux

theorem PEqualNP.Outside.L_lib_16997 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152704661908585176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16997_aux.witness, PEqualNP.Outside.L_lib_16997_aux.basis, by decide, ?_⟩
  decide +kernel
