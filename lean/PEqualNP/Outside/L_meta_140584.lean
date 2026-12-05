import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140584_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140584_aux

theorem PEqualNP.Outside.L_meta_140584 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (864704326030642380 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140584_aux.witness, PEqualNP.Outside.L_meta_140584_aux.basis, by decide, ?_⟩
  decide +kernel
