import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170880_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170880_aux

theorem PEqualNP.Outside.L_meta_170880 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3234840783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170880_aux.witness, PEqualNP.Outside.L_meta_170880_aux.basis, by decide, ?_⟩
  decide +kernel
