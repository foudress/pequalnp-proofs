import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151479_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151479_aux

theorem PEqualNP.Outside.L_meta_151479 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395259540303564 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151479_aux.witness, PEqualNP.Outside.L_meta_151479_aux.basis, by decide, ?_⟩
  decide +kernel
