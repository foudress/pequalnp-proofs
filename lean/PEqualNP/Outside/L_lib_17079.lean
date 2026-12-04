import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17079_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.and, [13, 4]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17079_aux

theorem PEqualNP.Outside.L_lib_17079 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889101619368951892 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17079_aux.witness, PEqualNP.Outside.L_lib_17079_aux.basis, by decide, ?_⟩
  decide +kernel
