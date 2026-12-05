import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144275_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [9, 4]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144275_aux

theorem PEqualNP.Outside.L_meta_144275 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446720618893126314 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144275_aux.witness, PEqualNP.Outside.L_meta_144275_aux.basis, by decide, ?_⟩
  decide +kernel
