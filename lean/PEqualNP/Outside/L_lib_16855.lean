import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16855_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 3]⟩,
    ⟨.or, [15, 14]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16855_aux

theorem PEqualNP.Outside.L_lib_16855 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375811654735833175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16855_aux.witness, PEqualNP.Outside.L_lib_16855_aux.basis, by decide, ?_⟩
  decide +kernel
