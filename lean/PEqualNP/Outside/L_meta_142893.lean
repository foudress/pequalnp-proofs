import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142893_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [1, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142893_aux

theorem PEqualNP.Outside.L_meta_142893 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395255531667524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_142893_aux.witness, PEqualNP.Outside.L_meta_142893_aux.basis, by decide, ?_⟩
  decide +kernel
