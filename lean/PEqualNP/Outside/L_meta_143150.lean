import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143150_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143150_aux

theorem PEqualNP.Outside.L_meta_143150 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743853234563584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_143150_aux.witness, PEqualNP.Outside.L_meta_143150_aux.basis, by decide, ?_⟩
  decide +kernel
