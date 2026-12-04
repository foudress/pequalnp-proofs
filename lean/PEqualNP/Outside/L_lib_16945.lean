import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16945_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16945_aux

theorem PEqualNP.Outside.L_lib_16945 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6845482430316427312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16945_aux.witness, PEqualNP.Outside.L_lib_16945_aux.basis, by decide, ?_⟩
  decide +kernel
