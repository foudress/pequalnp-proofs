import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144997_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144997_aux

theorem PEqualNP.Outside.L_meta_144997 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12317532931489835680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144997_aux.witness, PEqualNP.Outside.L_meta_144997_aux.basis, by decide, ?_⟩
  decide +kernel
