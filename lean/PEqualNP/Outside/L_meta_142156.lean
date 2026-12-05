import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142156_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142156_aux

theorem PEqualNP.Outside.L_meta_142156 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744000695107583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142156_aux.witness, PEqualNP.Outside.L_meta_142156_aux.basis, by decide, ?_⟩
  decide +kernel
