import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16796_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.or, [15, 14]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16796_aux

theorem PEqualNP.Outside.L_lib_16796 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (76560085580643840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16796_aux.witness, PEqualNP.Outside.L_lib_16796_aux.basis, by decide, ?_⟩
  decide +kernel
