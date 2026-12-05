import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151246_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151246_aux

theorem PEqualNP.Outside.L_meta_151246 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3978709506107324415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151246_aux.witness, PEqualNP.Outside.L_meta_151246_aux.basis, by decide, ?_⟩
  decide +kernel
