import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16638_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16638_aux

theorem PEqualNP.Outside.L_lib_16638 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16871305546474106629 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16638_aux.witness, PEqualNP.Outside.L_lib_16638_aux.basis, by decide, ?_⟩
  decide +kernel
