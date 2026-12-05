import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151245_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151245_aux

theorem PEqualNP.Outside.L_meta_151245 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14073967882141747 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151245_aux.witness, PEqualNP.Outside.L_meta_151245_aux.basis, by decide, ?_⟩
  decide +kernel
