import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149747_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149747_aux

theorem PEqualNP.Outside.L_meta_149747 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073708764979 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149747_aux.witness, PEqualNP.Outside.L_meta_149747_aux.basis, by decide, ?_⟩
  decide +kernel
