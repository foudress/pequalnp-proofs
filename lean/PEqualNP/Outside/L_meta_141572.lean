import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141572_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [4, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141572_aux

theorem PEqualNP.Outside.L_meta_141572 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446737480934686720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141572_aux.witness, PEqualNP.Outside.L_meta_141572_aux.basis, by decide, ?_⟩
  decide +kernel
