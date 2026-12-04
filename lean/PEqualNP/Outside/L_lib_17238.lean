import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17238_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [15, 0]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17238_aux

theorem PEqualNP.Outside.L_lib_17238 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17505493954688058026 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17238_aux.witness, PEqualNP.Outside.L_lib_17238_aux.basis, by decide, ?_⟩
  decide +kernel
