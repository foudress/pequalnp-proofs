import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16718_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [3, 15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16718_aux

theorem PEqualNP.Outside.L_lib_16718 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18303466758363837042 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16718_aux.witness, PEqualNP.Outside.L_lib_16718_aux.basis, by decide, ?_⟩
  decide +kernel
