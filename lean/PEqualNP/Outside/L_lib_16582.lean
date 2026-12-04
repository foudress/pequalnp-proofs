import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16582_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [12, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.and, [14, 4]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16582_aux

theorem PEqualNP.Outside.L_lib_16582 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14906860384433449642 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16582_aux.witness, PEqualNP.Outside.L_lib_16582_aux.basis, by decide, ?_⟩
  decide +kernel
