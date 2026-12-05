import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144925_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [8, 3]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144925_aux

theorem PEqualNP.Outside.L_meta_144925 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892232435367680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144925_aux.witness, PEqualNP.Outside.L_meta_144925_aux.basis, by decide, ?_⟩
  decide +kernel
