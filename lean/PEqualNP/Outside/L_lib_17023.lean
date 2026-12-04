import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17023_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [15, 6]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17023_aux

theorem PEqualNP.Outside.L_lib_17023 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9911157257218786703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17023_aux.witness, PEqualNP.Outside.L_lib_17023_aux.basis, by decide, ?_⟩
  decide +kernel
