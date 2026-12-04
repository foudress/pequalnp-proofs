import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17045_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [15, 12]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17045_aux

theorem PEqualNP.Outside.L_lib_17045 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12261659118191821055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_17045_aux.witness, PEqualNP.Outside.L_lib_17045_aux.basis, by decide, ?_⟩
  decide +kernel
