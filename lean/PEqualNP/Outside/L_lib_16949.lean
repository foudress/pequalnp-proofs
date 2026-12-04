import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16949_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16949_aux

theorem PEqualNP.Outside.L_lib_16949 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11538785343992110911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16949_aux.witness, PEqualNP.Outside.L_lib_16949_aux.basis, by decide, ?_⟩
  decide +kernel
