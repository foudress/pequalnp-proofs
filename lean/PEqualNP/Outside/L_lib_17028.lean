import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17028_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.and, [14, 8]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17028_aux

theorem PEqualNP.Outside.L_lib_17028 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23644258876849396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17028_aux.witness, PEqualNP.Outside.L_lib_17028_aux.basis, by decide, ?_⟩
  decide +kernel
