import AngleGrid
namespace BorosMoll.Dual

lemma near2 : Near 2 (98768834059513772619004024769342) 9 :=
  step_near (i:=0) zero_near first_near (by decide +kernel)
lemma near3 : Near 3 (97236992039767660183364583411876) 25 :=
  step_near (i:=1) first_near near2 (by decide +kernel)
lemma near4 : Near 4 (95105651629515357211643933337932) 64 :=
  step_near (i:=2) near2 near3 (by decide +kernel)
lemma near5 : Near 5 (92387953251128675612818318939669) 158 :=
  step_near (i:=3) near3 near4 (by decide +kernel)
lemma near6 : Near 6 (89100652418836786235970957141348) 385 :=
  step_near (i:=4) near4 near5 (by decide +kernel)
lemma near7 : Near 7 (85264016435409222151938345813021) 933 :=
  step_near (i:=5) near5 near6 (by decide +kernel)
lemma near8 : Near 8 (80901699437494742410229341718255) 2256 :=
  step_near (i:=6) near6 near7 (by decide +kernel)
lemma near9 : Near 9 (76040596560003093817459436484456) 5450 :=
  step_near (i:=7) near7 near8 (by decide +kernel)
lemma near10 : Near 10 (70710678118654752440084436210443) 13161 :=
  step_near (i:=8) near8 near9 (by decide +kernel)
lemma near11 : Near 11 (64944804833018365572632077089326) 31777 :=
  step_near (i:=9) near9 near10 (by decide +kernel)
lemma near12 : Near 12 (58778525229247312916870595463848) 76720 :=
  step_near (i:=10) near10 near11 (by decide +kernel)
lemma near13 : Near 13 (52249856471594886498789788017761) 185222 :=
  step_near (i:=11) near11 near12 (by decide +kernel)
lemma near14 : Near 14 (45399049973954679156040836635710) 447169 :=
  step_near (i:=12) near12 near13 (by decide +kernel)
lemma near15 : Near 15 (38268343236508977172845998402954) 1079565 :=
  step_near (i:=13) near13 near14 (by decide +kernel)
lemma near16 : Near 16 (30901699437494742410229341718187) 2606304 :=
  step_near (i:=14) near14 near15 (by decide +kernel)
lemma near17 : Near 17 (23344536385590541176774443020183) 6292178 :=
  step_near (i:=15) near15 near16 (by decide +kernel)
lemma near18 : Near 18 (15643446504023086901010531946604) 15190665 :=
  step_near (i:=16) near16 near17 (by decide +kernel)
lemma near19 : Near 19 (7845909572784494503296024599225) 36673513 :=
  step_near (i:=17) near17 near18 (by decide +kernel)
lemma near20 : Near 20 (-129) 88537696 :=
  step_near (i:=18) near18 near19 (by decide +kernel)
lemma near21 : Near 21 (-7845909572784494503296024599482) 213748910 :=
  step_near (i:=19) near19 near20 (by decide +kernel)
lemma near22 : Near 22 (-15643446504023086901010531946859) 516035521 :=
  step_near (i:=20) near20 near21 (by decide +kernel)
lemma near23 : Near 23 (-23344536385590541176774443020435) 1245819957 :=
  step_near (i:=21) near21 near22 (by decide +kernel)
lemma near24 : Near 24 (-30901699437494742410229341718434) 3007675440 :=
  step_near (i:=22) near22 near23 (by decide +kernel)
lemma near25 : Near 25 (-38268343236508977172845998403195) 7261170842 :=
  step_near (i:=23) near23 near24 (by decide +kernel)
lemma near26 : Near 26 (-45399049973954679156040836635944) 17530017129 :=
  step_near (i:=24) near24 near25 (by decide +kernel)
lemma near27 : Near 27 (-52249856471594886498789788017987) 42321205105 :=
  step_near (i:=25) near25 near26 (by decide +kernel)
lemma near28 : Near 28 (-58778525229247312916870595464064) 102172427344 :=
  step_near (i:=26) near26 near27 (by decide +kernel)
lemma near29 : Near 29 (-64944804833018365572632077089531) 246666059798 :=
  step_near (i:=27) near27 near28 (by decide +kernel)
lemma near30 : Near 30 (-70710678118654752440084436210636) 595504546945 :=
  step_near (i:=28) near28 near29 (by decide +kernel)
lemma near31 : Near 31 (-76040596560003093817459436484636) 1437675153693 :=
  step_near (i:=29) near29 near30 (by decide +kernel)
lemma near32 : Near 32 (-80901699437494742410229341718421) 3470854854336 :=
  step_near (i:=30) near30 near31 (by decide +kernel)
lemma near33 : Near 33 (-85264016435409222151938345813172) 8379384862370 :=
  step_near (i:=31) near31 near32 (by decide +kernel)
lemma near34 : Near 34 (-89100652418836786235970957141484) 20229624579081 :=
  step_near (i:=32) near32 near33 (by decide +kernel)
lemma near35 : Near 35 (-92387953251128675612818318939789) 48838634020537 :=
  step_near (i:=33) near33 near34 (by decide +kernel)
lemma near36 : Near 36 (-95105651629515357211643933338036) 117906892620160 :=
  step_near (i:=34) near34 near35 (by decide +kernel)
lemma near37 : Near 37 (-97236992039767660183364583411964) 284652419260862 :=
  step_near (i:=35) near35 near36 (by decide +kernel)
lemma near38 : Near 38 (-98768834059513772619004024769413) 687211731141889 :=
  step_near (i:=36) near36 near37 (by decide +kernel)
lemma near39 : Near 39 (-99691733373312797619777340874257) 1659075881544645 :=
  step_near (i:=37) near37 near38 (by decide +kernel)
lemma arc0 : CoversArc 0 ⟨0,1541334⟩ :=
  covers_cosine zero_near first_near (by decide +kernel)
lemma arc1 : CoversArc 1 ⟨1541333,6155830⟩ :=
  covers_cosine first_near near2 (by decide +kernel)
lemma arc2 : CoversArc 2 ⟨6155829,13815040⟩ :=
  covers_cosine near2 near3 (by decide +kernel)
lemma arc3 : CoversArc 3 ⟨13815039,24471742⟩ :=
  covers_cosine near3 near4 (by decide +kernel)
lemma arc4 : CoversArc 4 ⟨24471741,38060234⟩ :=
  covers_cosine near4 near5 (by decide +kernel)
lemma arc5 : CoversArc 5 ⟨38060233,54496738⟩ :=
  covers_cosine near5 near6 (by decide +kernel)
lemma arc6 : CoversArc 6 ⟨54496737,73679918⟩ :=
  covers_cosine near6 near7 (by decide +kernel)
lemma arc7 : CoversArc 7 ⟨73679917,95491503⟩ :=
  covers_cosine near7 near8 (by decide +kernel)
lemma arc8 : CoversArc 8 ⟨95491502,119797018⟩ :=
  covers_cosine near8 near9 (by decide +kernel)
lemma arc9 : CoversArc 9 ⟨119797017,146446610⟩ :=
  covers_cosine near9 near10 (by decide +kernel)
lemma arc10 : CoversArc 10 ⟨146446609,175275976⟩ :=
  covers_cosine near10 near11 (by decide +kernel)
lemma arc11 : CoversArc 11 ⟨175275975,206107374⟩ :=
  covers_cosine near11 near12 (by decide +kernel)
lemma arc12 : CoversArc 12 ⟨206107373,238750718⟩ :=
  covers_cosine near12 near13 (by decide +kernel)
lemma arc13 : CoversArc 13 ⟨238750717,273004751⟩ :=
  covers_cosine near13 near14 (by decide +kernel)
lemma arc14 : CoversArc 14 ⟨273004750,308658284⟩ :=
  covers_cosine near14 near15 (by decide +kernel)
lemma arc15 : CoversArc 15 ⟨308658283,345491503⟩ :=
  covers_cosine near15 near16 (by decide +kernel)
lemma arc16 : CoversArc 16 ⟨345491502,383277319⟩ :=
  covers_cosine near16 near17 (by decide +kernel)
lemma arc17 : CoversArc 17 ⟨383277318,421782768⟩ :=
  covers_cosine near17 near18 (by decide +kernel)
lemma arc18 : CoversArc 18 ⟨421782767,460770453⟩ :=
  covers_cosine near18 near19 (by decide +kernel)
lemma arc19 : CoversArc 19 ⟨460770452,500000001⟩ :=
  covers_cosine near19 near20 (by decide +kernel)
lemma arc20 : CoversArc 20 ⟨499999999,539229548⟩ :=
  covers_cosine near20 near21 (by decide +kernel)
lemma arc21 : CoversArc 21 ⟨539229547,578217233⟩ :=
  covers_cosine near21 near22 (by decide +kernel)
lemma arc22 : CoversArc 22 ⟨578217232,616722682⟩ :=
  covers_cosine near22 near23 (by decide +kernel)
lemma arc23 : CoversArc 23 ⟨616722681,654508498⟩ :=
  covers_cosine near23 near24 (by decide +kernel)
lemma arc24 : CoversArc 24 ⟨654508497,691341717⟩ :=
  covers_cosine near24 near25 (by decide +kernel)
lemma arc25 : CoversArc 25 ⟨691341716,726995250⟩ :=
  covers_cosine near25 near26 (by decide +kernel)
lemma arc26 : CoversArc 26 ⟨726995249,761249283⟩ :=
  covers_cosine near26 near27 (by decide +kernel)
lemma arc27 : CoversArc 27 ⟨761249282,793892627⟩ :=
  covers_cosine near27 near28 (by decide +kernel)
lemma arc28 : CoversArc 28 ⟨793892626,824724025⟩ :=
  covers_cosine near28 near29 (by decide +kernel)
lemma arc29 : CoversArc 29 ⟨824724024,853553391⟩ :=
  covers_cosine near29 near30 (by decide +kernel)
lemma arc30 : CoversArc 30 ⟨853553390,880202983⟩ :=
  covers_cosine near30 near31 (by decide +kernel)
lemma arc31 : CoversArc 31 ⟨880202982,904508498⟩ :=
  covers_cosine near31 near32 (by decide +kernel)
lemma arc32 : CoversArc 32 ⟨904508497,926320083⟩ :=
  covers_cosine near32 near33 (by decide +kernel)
lemma arc33 : CoversArc 33 ⟨926320082,945503263⟩ :=
  covers_cosine near33 near34 (by decide +kernel)
lemma arc34 : CoversArc 34 ⟨945503262,961939767⟩ :=
  covers_cosine near34 near35 (by decide +kernel)
lemma arc35 : CoversArc 35 ⟨961939766,975528259⟩ :=
  covers_cosine near35 near36 (by decide +kernel)
lemma arc36 : CoversArc 36 ⟨975528258,986184961⟩ :=
  covers_cosine near36 near37 (by decide +kernel)
lemma arc37 : CoversArc 37 ⟨986184960,993844171⟩ :=
  covers_cosine near37 near38 (by decide +kernel)
lemma arc38 : CoversArc 38 ⟨993844170,998458667⟩ :=
  covers_cosine near38 near39 (by decide +kernel)
lemma arc39 : CoversArc 39 ⟨998458666,1000000000⟩ :=
  covers_cosine near39 nearForty (by decide +kernel)
def arcs : List Arc := [
  ⟨0,1541334⟩,
  ⟨1541333,6155830⟩,
  ⟨6155829,13815040⟩,
  ⟨13815039,24471742⟩,
  ⟨24471741,38060234⟩,
  ⟨38060233,54496738⟩,
  ⟨54496737,73679918⟩,
  ⟨73679917,95491503⟩,
  ⟨95491502,119797018⟩,
  ⟨119797017,146446610⟩,
  ⟨146446609,175275976⟩,
  ⟨175275975,206107374⟩,
  ⟨206107373,238750718⟩,
  ⟨238750717,273004751⟩,
  ⟨273004750,308658284⟩,
  ⟨308658283,345491503⟩,
  ⟨345491502,383277319⟩,
  ⟨383277318,421782768⟩,
  ⟨421782767,460770453⟩,
  ⟨460770452,500000001⟩,
  ⟨499999999,539229548⟩,
  ⟨539229547,578217233⟩,
  ⟨578217232,616722682⟩,
  ⟨616722681,654508498⟩,
  ⟨654508497,691341717⟩,
  ⟨691341716,726995250⟩,
  ⟨726995249,761249283⟩,
  ⟨761249282,793892627⟩,
  ⟨793892626,824724025⟩,
  ⟨824724024,853553391⟩,
  ⟨853553390,880202983⟩,
  ⟨880202982,904508498⟩,
  ⟨904508497,926320083⟩,
  ⟨926320082,945503263⟩,
  ⟨945503262,961939767⟩,
  ⟨961939766,975528259⟩,
  ⟨975528258,986184961⟩,
  ⟨986184960,993844171⟩,
  ⟨993844170,998458667⟩,
  ⟨998458666,1000000000⟩]
set_option maxRecDepth 2000 in
theorem arcs_good : GoodGrid 0 arcs := by
  unfold arcs
  refine GoodGrid.next arc0 ?_
  refine GoodGrid.next arc1 ?_
  refine GoodGrid.next arc2 ?_
  refine GoodGrid.next arc3 ?_
  refine GoodGrid.next arc4 ?_
  refine GoodGrid.next arc5 ?_
  refine GoodGrid.next arc6 ?_
  refine GoodGrid.next arc7 ?_
  refine GoodGrid.next arc8 ?_
  refine GoodGrid.next arc9 ?_
  refine GoodGrid.next arc10 ?_
  refine GoodGrid.next arc11 ?_
  refine GoodGrid.next arc12 ?_
  refine GoodGrid.next arc13 ?_
  refine GoodGrid.next arc14 ?_
  refine GoodGrid.next arc15 ?_
  refine GoodGrid.next arc16 ?_
  refine GoodGrid.next arc17 ?_
  refine GoodGrid.next arc18 ?_
  refine GoodGrid.next arc19 ?_
  refine GoodGrid.next arc20 ?_
  refine GoodGrid.next arc21 ?_
  refine GoodGrid.next arc22 ?_
  refine GoodGrid.next arc23 ?_
  refine GoodGrid.next arc24 ?_
  refine GoodGrid.next arc25 ?_
  refine GoodGrid.next arc26 ?_
  refine GoodGrid.next arc27 ?_
  refine GoodGrid.next arc28 ?_
  refine GoodGrid.next arc29 ?_
  refine GoodGrid.next arc30 ?_
  refine GoodGrid.next arc31 ?_
  refine GoodGrid.next arc32 ?_
  refine GoodGrid.next arc33 ?_
  refine GoodGrid.next arc34 ?_
  refine GoodGrid.next arc35 ?_
  refine GoodGrid.next arc36 ?_
  refine GoodGrid.next arc37 ?_
  refine GoodGrid.next arc38 ?_
  refine GoodGrid.next arc39 ?_
  exact GoodGrid.finish
#print axioms arcs_good
end BorosMoll.Dual
