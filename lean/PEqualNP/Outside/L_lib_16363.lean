import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16363_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16363_aux

theorem PEqualNP.Outside.L_lib_16363 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4786173512782064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16363_aux.witness, PEqualNP.Outside.L_lib_16363_aux.basis, by decide, ?_⟩
  decide +kernel
