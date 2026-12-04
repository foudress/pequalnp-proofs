import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146372_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146372_aux

theorem PEqualNP.Outside.L_meta_146372 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446735243256756087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146372_aux.witness, PEqualNP.Outside.L_meta_146372_aux.basis, by decide, ?_⟩
  decide +kernel
