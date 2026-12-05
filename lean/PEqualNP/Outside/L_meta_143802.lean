import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143802_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143802_aux

theorem PEqualNP.Outside.L_meta_143802 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757414024538750975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_143802_aux.witness, PEqualNP.Outside.L_meta_143802_aux.basis, by decide, ?_⟩
  decide +kernel
