import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16379_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16379_aux

theorem PEqualNP.Outside.L_lib_16379 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361517850773681920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16379_aux.witness, PEqualNP.Outside.L_lib_16379_aux.basis, by decide, ?_⟩
  decide +kernel
