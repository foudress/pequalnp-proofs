import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16736_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [15, 14]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16736_aux

theorem PEqualNP.Outside.L_lib_16736 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16108121925615812867 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16736_aux.witness, PEqualNP.Outside.L_lib_16736_aux.basis, by decide, ?_⟩
  decide +kernel
