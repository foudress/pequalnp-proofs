import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16407_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16407_aux

theorem PEqualNP.Outside.L_lib_16407 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446590438433649783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16407_aux.witness, PEqualNP.Outside.L_lib_16407_aux.basis, by decide, ?_⟩
  decide +kernel
