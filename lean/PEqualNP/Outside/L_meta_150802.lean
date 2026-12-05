import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150802_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150802_aux

theorem PEqualNP.Outside.L_meta_150802 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374874129644956330 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150802_aux.witness, PEqualNP.Outside.L_meta_150802_aux.basis, by decide, ?_⟩
  decide +kernel
