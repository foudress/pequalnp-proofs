import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16781_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [15, 13]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16781_aux

theorem PEqualNP.Outside.L_lib_16781 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14770119005951375154 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16781_aux.witness, PEqualNP.Outside.L_lib_16781_aux.basis, by decide, ?_⟩
  decide +kernel
