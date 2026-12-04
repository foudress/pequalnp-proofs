import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16858_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16858_aux

theorem PEqualNP.Outside.L_lib_16858 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422815393513799685 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16858_aux.witness, PEqualNP.Outside.L_lib_16858_aux.basis, by decide, ?_⟩
  decide +kernel
