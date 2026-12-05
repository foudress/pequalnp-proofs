import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151559_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151559_aux

theorem PEqualNP.Outside.L_meta_151559 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4294967091 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151559_aux.witness, PEqualNP.Outside.L_meta_151559_aux.basis, by decide, ?_⟩
  decide +kernel
