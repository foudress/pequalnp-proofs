import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16624_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16624_aux

theorem PEqualNP.Outside.L_lib_16624 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5620698700620804272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16624_aux.witness, PEqualNP.Outside.L_lib_16624_aux.basis, by decide, ?_⟩
  decide +kernel
