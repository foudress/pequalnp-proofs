import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157572_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157572_aux

theorem PEqualNP.Outside.L_meta_157572 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9847833803219795967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157572_aux.witness, PEqualNP.Outside.L_meta_157572_aux.basis, by decide, ?_⟩
  decide +kernel
