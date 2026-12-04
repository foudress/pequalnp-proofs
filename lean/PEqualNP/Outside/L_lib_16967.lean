import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16967_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16967_aux

theorem PEqualNP.Outside.L_lib_16967 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69806885061585640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16967_aux.witness, PEqualNP.Outside.L_lib_16967_aux.basis, by decide, ?_⟩
  decide +kernel
