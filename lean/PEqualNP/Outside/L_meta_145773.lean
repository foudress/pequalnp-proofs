import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145773_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145773_aux

theorem PEqualNP.Outside.L_meta_145773 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6184944038019683797 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145773_aux.witness, PEqualNP.Outside.L_meta_145773_aux.basis, by decide, ?_⟩
  decide +kernel
