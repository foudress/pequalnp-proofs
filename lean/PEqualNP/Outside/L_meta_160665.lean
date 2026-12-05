import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160665_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [9, 2]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160665_aux

theorem PEqualNP.Outside.L_meta_160665 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516526735600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_160665_aux.witness, PEqualNP.Outside.L_meta_160665_aux.basis, by decide, ?_⟩
  decide +kernel
