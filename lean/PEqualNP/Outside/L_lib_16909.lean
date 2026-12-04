import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16909_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [3, 14]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16909_aux

theorem PEqualNP.Outside.L_lib_16909 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17649324433694846976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16909_aux.witness, PEqualNP.Outside.L_lib_16909_aux.basis, by decide, ?_⟩
  decide +kernel
