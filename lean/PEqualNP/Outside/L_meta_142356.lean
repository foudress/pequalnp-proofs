import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142356_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [5, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142356_aux

theorem PEqualNP.Outside.L_meta_142356 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073451663360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142356_aux.witness, PEqualNP.Outside.L_meta_142356_aux.basis, by decide, ?_⟩
  decide +kernel
