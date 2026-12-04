import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16681_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [13, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16681_aux

theorem PEqualNP.Outside.L_lib_16681 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18397204481749690922 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16681_aux.witness, PEqualNP.Outside.L_lib_16681_aux.basis, by decide, ?_⟩
  decide +kernel
