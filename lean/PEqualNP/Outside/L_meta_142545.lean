import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142545_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 4]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142545_aux

theorem PEqualNP.Outside.L_meta_142545 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445055228143206400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142545_aux.witness, PEqualNP.Outside.L_meta_142545_aux.basis, by decide, ?_⟩
  decide +kernel
