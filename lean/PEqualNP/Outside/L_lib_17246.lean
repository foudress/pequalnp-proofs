import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17246_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [9, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17246_aux

theorem PEqualNP.Outside.L_lib_17246 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1270280764862954154 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_17246_aux.witness, PEqualNP.Outside.L_lib_17246_aux.basis, by decide, ?_⟩
  decide +kernel
